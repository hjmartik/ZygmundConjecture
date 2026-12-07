// Support shared single-line and inclusive line-range URLs, including browser history.
(() => {
  const code = document.querySelector('pre.source');
  if (!code) return;
  let marked = [];
  function update() {
    for (const line of marked) line.classList.remove('source-range');
    marked = [];
    const match = /^#L([1-9]\d*)-L([1-9]\d*)$/.exec(location.hash);
    if (!match) return;
    const first = Number(match[1]), last = Number(match[2]);
    if (last < first || !document.getElementById('L' + last)) return;
    for (let n=first;n<=last;n++) {
      const line = document.getElementById('L'+n);
      if (!line || !code.contains(line)) return;
      marked.push(line);
      line.classList.add('source-range');
    }
    marked[0]?.scrollIntoView({block:'start'});
  }
  window.addEventListener('hashchange', update);
  update();
})();
