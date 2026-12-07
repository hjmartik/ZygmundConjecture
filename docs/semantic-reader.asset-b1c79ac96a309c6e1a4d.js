(() => {
  const source = document.querySelector('pre.source');
  const toolbar = document.querySelector('.lean-reader-tools');
  if (!toolbar || !source) return;
  const inspect = toolbar.querySelector('#lean-inspect');
  const instructions = toolbar.querySelector('#lean-instructions');
  const tip = document.getElementById('lean-tip');
  const panel = document.getElementById('lean-goals');
  const title = document.getElementById('lean-panel-title');
  const body = document.getElementById('lean-panel-body');
  const cache = new Map();
  const apiTipsURL = new URL('api-tips.asset-6448ae4fa9e0b726ba4b.json', document.currentScript.src);
  let apiTips;
  const inspectable = '[data-symbol], [data-tip], a[data-upstream-name]:not(:has([data-tip]))';
  let tooltipTarget;
  let tooltipAnchor;
  let tooltipTimer;
  let inspected;
  let origin;
  let goalButton;
  let panelGeneration = 0;
  let inspecting = false;
  let keyboardTokens;
  let keyboardPositions;

  toolbar.hidden = false;
  document.documentElement.classList.add('lean-reader-ready');

  function element(tag, text, className) {
    const node = document.createElement(tag);
    node.textContent = text;
    if (className) node.className = className;
    return node;
  }
  function load(chunk, kind) {
    const key = chunk + '.' + kind;
    if (!cache.has(key)) {
      const url = new URL(location.href);
      url.hash = '';
      url.search = '';
      url.searchParams.set('v', toolbar.dataset.readingVersion);
      url.pathname += '.' + key + '.json';
      cache.set(key, fetch(url).then(response => {
        if (!response.ok) throw Error('Missing reading data');
        return response.json();
      }).catch(error => { cache.delete(key); throw error; }));
    }
    return cache.get(key);
  }
  async function declarationTip(name) {
    // A macro such as ∑ can have a resolved declaration and no token-level signature.
    try {
      apiTips ??= fetch(apiTipsURL).then(response => {
        if (!response.ok) throw Error('Unavailable declaration types');
        return response.json();
      }).catch(error => { apiTips = null; throw error; });
      const catalogue = await apiTips;
      if (Object.hasOwn(catalogue, name)) return catalogue[name];
    } catch { /* A source-only build can omit the API catalogue. */ }
    return [name, ''];
  }
  async function tipContents(node) {
    let row;
    if (node.dataset.tip === undefined) {
      row = node.dataset.upstreamName ? await declarationTip(node.dataset.upstreamName) : [node.textContent, ''];
    } else {
      const [chunk, id] = node.dataset.tip.split('.');
      row = (await load(chunk, 'tips'))[Number(id)];
    }
    await window.loadLeanCardNames();
    const contents = window.leanDeclarationContents(...row);
    const target = node.closest('a');
    if (target) {
      const links = element('div', '', 'lean-panel-links');
      const name = target.dataset.upstreamName;
      const link = element('a', name ? 'Pinned source' : 'Go to declaration');
      link.href = target.href;
      links.append(link);
      if (name) {
        const docs = element('a', 'Current Mathlib documentation');
        docs.href = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=' + encodeURIComponent(name) + '#doc';
        links.append(docs);
      }
      contents.push(links);
    }
    if (node.dataset.symbol !== undefined) {
      const reading = await window.sourceReadingLinks?.([node.dataset.symbol]);
      if (reading?.length) {
        const nav = element('div','','lean-panel-links');
        nav.append(...reading);
        contents.push(nav);
      }
      const action = element('button', 'Find references', 'lean-find-references');
      action.type = 'button';
      action.dataset.findReferences = node.dataset.symbol;
      contents.push(action);
    }
    return contents;
  }
  function hideTip() {
    clearTimeout(tooltipTimer);
    tooltipAnchor?.removeAttribute('aria-describedby');
    tooltipAnchor?.removeAttribute('aria-details');
    tooltipAnchor = null;
    tooltipTarget = null;
    tip.hidden = true;
  }
  function positionTip() {
    if (!tooltipTarget || tip.hidden) return;
    const rect = tooltipTarget.getBoundingClientRect();
    const {width, height} = tip.getBoundingClientRect();
    const left = Math.max(8, Math.min(rect.left, document.documentElement.clientWidth - width - 8));
    const below = rect.bottom + 5;
    const top = below + height <= innerHeight - 8 ? below : Math.max(8, rect.top - height - 5);
    tip.style.left = left + 'px';
    tip.style.top = top + 'px';
  }
  function scheduleTip(node, delay, anchor = node) {
    hideTip();
    if (!node || !panel.hidden || inspecting) return;
    tooltipTarget = node;
    tooltipAnchor = anchor;
    tooltipTimer = setTimeout(async () => {
      let contents;
      try { contents = await tipContents(node); }
      catch { contents = [element('p', 'Type information could not be loaded.')]; }
      if (tooltipTarget !== node) return;
      tip.replaceChildren(...contents);
      const interactive = !!tip.querySelector('a, button');
      tip.setAttribute('role', interactive ? 'dialog' : 'tooltip');
      if (interactive) tip.setAttribute('aria-label', 'Lean type and documentation');
      else tip.removeAttribute('aria-label');
      anchor.setAttribute(interactive ? 'aria-details' : 'aria-describedby', tip.id);
      tip.hidden = false;
      positionTip();
    }, delay);
  }
  function leaveTip() {
    clearTimeout(tooltipTimer);
    tooltipTimer = setTimeout(() => { if (!tip.contains(document.activeElement)) hideTip(); }, 300);
  }
  source.addEventListener('pointerover', event => {
    if (event.pointerType === 'touch') return;
    const node = event.target.closest(inspectable);
    if (node && node !== tooltipTarget) scheduleTip(node, 180);
  });
  source.addEventListener('pointerout', event => {
    if (event.target.closest(inspectable) && !tip.contains(event.relatedTarget)) leaveTip();
  });
  tip.addEventListener('pointerenter', () => clearTimeout(tooltipTimer));
  tip.addEventListener('pointerleave', leaveTip);
  source.addEventListener('focusin', event => {
    const node = event.target.closest(inspectable) || event.target.closest('a')?.querySelector('[data-tip]');
    if (node) scheduleTip(node, 0, event.target);
  });
  source.addEventListener('focusout', event => {
    if (!tip.contains(event.relatedTarget)) hideTip();
  });
  tip.addEventListener('focusout', event => {
    if (!tip.contains(event.relatedTarget)) hideTip();
  });
  source.addEventListener('keydown', event => {
    if (event.key !== 'ArrowDown' || inspecting || tip.hidden || event.target !== tooltipAnchor) return;
    const first = tip.querySelector('a, button');
    if (first) { event.preventDefault(); first.focus({preventScroll:true}); }
  });
  window.addEventListener('scroll', hideTip, {passive:true});
  source.addEventListener('scroll', hideTip, {passive:true});
  window.addEventListener('resize', positionTip);

  function markInspected(node) {
    if (inspected) {
      inspected.classList.remove('lean-active');
      inspected.removeAttribute('tabindex');
    }
    inspected = node;
    if (node) {
      node.classList.add('lean-active');
      node.tabIndex = -1;
    }
  }
  function closePanel(restore = true) {
    panelGeneration++;
    panel.hidden = true;
    if (goalButton) goalButton.setAttribute('aria-expanded', 'false');
    goalButton = null;
    if (restore && origin?.isConnected) {
      origin.focus({preventScroll:true});
      if (!inspecting && inspected) {
        inspected.classList.remove('lean-active');
        hideTip();
      }
    }
    origin = null;
  }
  function openPanel(heading, trigger, focusPanel) {
    closePanel(false);
    hideTip();
    origin = trigger;
    title.textContent = heading;
    body.replaceChildren(element('p', 'Loading…'));
    panel.hidden = false;
    if (focusPanel) panel.focus({preventScroll:true});
    return panelGeneration;
  }

  async function showName(node, focusPanel) {
    markInspected(node);
    const request = openPanel('Lean type and documentation', node, focusPanel);
    try {
      const contents = await tipContents(node);
      if (request !== panelGeneration) return;
      body.replaceChildren(...contents);
    } catch {
      if (request === panelGeneration) body.replaceChildren(element('p', 'Type information could not be loaded. Select the name to retry.'));
    }
  }

  async function showGoals(button) {
    if (!panel.hidden && goalButton === button) { closePanel(); return; }
    const line = Number(button.closest('.line').id.slice(1));
    const request = openPanel('Proof state · line ' + line, button, true);
    goalButton = button;
    button.setAttribute('aria-expanded', 'true');
    try {
      const [data] = await Promise.all([load(button.dataset.goals,'goals'),window.loadLeanCardNames()]);
      if (request !== panelGeneration) return;
      const steps = data.steps.filter(step => step[0] === line);
      if (!steps.length) throw Error('Missing proof state');
      body.replaceChildren();
      const states = document.createElement('div');
      function display(index) {
        const [, , step, ids] = steps[index];
        // Verso records initial states on by and branch arrows. Other regions can
        // include nested syntax, so only label steps with unambiguous timing.
        let heading = 'Proof state';
        if (step === 'by') heading = 'Initial proof state';
        else if (step === '=>') heading = 'Proof state at branch entry';
        else if (/^(?:obtain|have|suffices|let|replace|intro|intros|apply|exact|refine|constructor|simp|simpa|rw|rewrite|rfl|linarith|omega|assumption)\b/u.test(step) && !step.endsWith('=>')) {
          heading = 'Proof state after this step';
        }
        title.textContent = heading + ' · line ' + line;
        states.replaceChildren();
        if (!ids.length) states.append(element('p', 'No goals.'));
        ids.forEach((id, i) => {
          const [name, conclusion, hypotheses] = data.goals[id];
          if (ids.length > 1 || name) states.append(element('h3', 'Goal ' + (i + 1) + (name ? ' · ' + name : '')));
          states.append(window.leanExpression(data.strings[conclusion],'pre',data.marks[conclusion]));
          if (hypotheses.length) {
            const details = document.createElement('details');
            details.open = ids.length === 1;
            const context=document.createElement('pre');
            context.className='lean-expression';
            hypotheses.forEach((h,j)=>{
              if (j) context.append('\n');
              context.append(...window.leanExpression(data.strings[h],'span',data.marks[h]).childNodes);
            });
            details.append(element('summary','Local context ('+hypotheses.length+')'),context);
            states.append(details);
          }
        });
      }
      if (steps.length > 1) {
        const select = document.createElement('select');
        select.id = 'lean-proof-step';
        steps.forEach((step, i) => select.append(new Option('Column ' + step[1] + ' · ' + step[2], String(i))));
        const label = element('label', 'Proof step ');
        label.htmlFor = select.id;
        label.append(select);
        body.append(label);
        select.addEventListener('change', () => display(Number(select.value)));
      } else body.append(window.leanExpression(steps[0][2], 'code'));
      body.append(states);
      display(0);
    } catch {
      if (request === panelGeneration) body.replaceChildren(element('p', 'The proof state could not be loaded. Close and select the diamond to retry.'));
    }
  }
  function setInspect(mode) {
    closePanel(false);
    hideTip();
    inspecting = mode;
    document.documentElement.classList.toggle('lean-inspecting', mode);
    inspect.setAttribute('aria-pressed', String(mode));
    instructions.textContent = mode
      ? 'Select a name, or use the arrow keys in the source. Press Enter for its details. Escape closes the panel.'
      : 'Hover over a name for its type, or use Inspect names. Project name cards also offer Find references.';
    if (!mode) { markInspected(null); return; }
    source.focus({preventScroll:true});
  }
  inspect?.addEventListener('click', () => setInspect(!inspecting));
  document.getElementById('lean-close').addEventListener('click', () => closePanel());
  document.addEventListener('keydown', event => {
    if (event.key !== 'Escape') return;
    if (!tip.hidden) {
      if (tip.contains(document.activeElement)) tooltipAnchor?.focus({preventScroll:true});
      hideTip();
    }
    else if (!panel.hidden) closePanel();
    else if (inspecting) { setInspect(false); inspect.focus({preventScroll:true}); }
  });
  source.addEventListener('click', event => {
    const button = event.target.closest('.lean-step');
    if (button) { showGoals(button); return; }
    const node = event.target.closest(inspectable);
    if (node && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey &&
        (inspecting || !node.closest('a')) && !window.getSelection()?.toString()) {
      event.preventDefault();
      showName(node, true);
    }
  });
  source.addEventListener('keydown', event => {
    if (!inspecting || event.altKey || event.ctrlKey || event.metaKey) return;
    const directions = ['ArrowRight', 'ArrowLeft', 'ArrowDown', 'ArrowUp'];
    const direct = directions.indexOf(event.key);
    const focused = event.target.closest(inspectable) || event.target.closest('a')?.querySelector('[data-tip]');
    if (event.key === 'Enter' && focused) {
      event.preventDefault(); showName(focused, true); return;
    }
    if (direct < 0) return;
    event.preventDefault();
    if (!keyboardTokens) {
      keyboardTokens = [...source.querySelectorAll(inspectable)];
      keyboardPositions = new Map(keyboardTokens.map((node, index) => [node, index]));
    }
    const nodes = keyboardTokens;
    const at = focused || inspected;
    let index = keyboardPositions.get(at) ?? -1;
    const delta = direct === 0 || direct === 2 ? 1 : -1;
    if (index < 0) {
      const anchored = location.hash.match(/^#(L\d+)(?:-L\d+)?$/);
      const hashLine = anchored && document.getElementById(anchored[1]);
      index = hashLine ? nodes.findIndex(n => !(hashLine.compareDocumentPosition(n) & Node.DOCUMENT_POSITION_PRECEDING)) : 0;
      if (index < 0) index = nodes.length-1;
    } else {
      index += delta;
      if (direct >= 2) {
        const line = at.closest('.line');
        while (nodes[index]?.closest('.line') === line) index += delta;
      }
    }
    const next = nodes[index];
    if (!next) return;
    next.tabIndex = -1;
    next.focus({preventScroll:true});
    next.scrollIntoView({block:'nearest',inline:'nearest',behavior:'instant'});
    showName(next, false);
  });
})();
