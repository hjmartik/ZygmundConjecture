// Connect the independently compiled statements, the public theorem guides and the checked exports.
import fs from 'node:fs';
import path from 'node:path';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {isDeepStrictEqual} from 'node:util';

const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const read = file => JSON.parse(fs.readFileSync(file,'utf8'));
const escape = s => s.replaceAll('&','&amp;').replaceAll('"','&quot;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const sourcePage = loc => 'source/' + loc.file + '.html#L' + loc.line;
const relative = (from, to) => path.posix.relative(path.posix.dirname(from),to.split('#')[0]) + '#' + to.split('#')[1];
const locationKey = loc => loc.file + ':' + loc.line;
const withoutLast = name => name.slice(0,name.lastIndexOf('.'));
const leaf = name => name.slice(name.lastIndexOf('.')+1);

export function loadProofNavigation(root, options = {}) {
  const api = options.apiRoot ?? path.join(root,'docs/api');
  const apiData = read(path.join(api,'declarations/declaration-data.bmp')).declarations;
  const compiled = JSON.parse(gunzipSync(fs.readFileSync(options.declarations ?? path.join(root,'tools/site/proof-declarations.json.gz'))));
  const manifest = fs.readFileSync(path.join(root,'verification/SOURCE-MANIFEST.json'));
  if (compiled.version !== 1 || compiled.manifest !== digest(manifest)) throw Error('Stale proof declaration locations');
  const files = compiled.files;
  const locations = new Map();
  const ambiguous = new Set();
  const search = [];
  for (const [name,i,line,kind,exact] of compiled.rows) {
    const loc = {name,file:files[i],line,kind,exact};
    if (locations.has(name)) ambiguous.add(name);
    locations.set(name,loc);
    if (kind === 'theorem') search.push(loc);
  }
  const lookup = name => {
    const loc = locations.get(name);
    if (!loc || ambiguous.has(name)) throw Error('Missing or ambiguous declaration: ' + name);
    return loc;
  };

  const forwards = new Map(), reverse = new Map();
  function add(statement, loc, label, {variant = false} = {}) {
    const apiRecord = apiData[statement];
    if (!apiRecord || apiRecord.sourceProof) throw Error('Missing statement in the declaration reference: ' + statement);
    if (!forwards.has(statement)) forwards.set(statement,[]);
    const links = forwards.get(statement);
    const href = sourcePage(loc);
    if (links.some(link => link.href === href)) return;
    links.push({name:loc.name, label, href, variant});
    if (variant) return;
    const key = locationKey(loc);
    if (!reverse.has(key)) reverse.set(key,[]);
    reverse.get(key).push({name:statement, label:'Statement · ' + leaf(statement), href:'api/' + apiRecord.docLink.replace(/^\.\//,'')});
  }
  const targets = read(path.join(root,'verification/comparator/TARGETS.json')).targets;
  const pass = read(path.join(root,'verification/records/linux/PASS.json'));
  if (pass.status !== 'pass' || !isDeepStrictEqual(pass.target_map,Object.fromEntries(targets.map(t => [t.export,t])))) {
    throw Error('Comparison targets differ from the release verification record');
  }
  const targetByContract = new Map(targets.map(t => [t.contract,t]));
  if (targetByContract.size !== targets.length) throw Error('Duplicate comparison contract');
  const solutionFile = 'verification/comparator/Solution.lean';
  const solution = fs.readFileSync(path.join(root,solutionFile),'utf8');
  if (digest(solution) !== JSON.parse(manifest).sha256[solutionFile]) throw Error('Stale Solution source');
  const exportLines = new Map();
  for (const [i,line] of solution.split('\n').entries()) {
    const match = /^public theorem (\S+) :/.exec(line);
    if (match) exportLines.set(match[1],i+1);
  }
  function application(t) {
    const line = exportLines.get(t.export);
    if (!line) throw Error('Missing proof export: ' + t.export);
    return {file:solutionFile, line, name:t.export};
  }
  const routes = new Map([
    ['Zygmund.Proofs.reyMaximalAndSparseOverlapByMartingales','Martingale proof'],
    ['Zygmund.Proofs.reyMaximalAndSparseOverlapByCounting','Counting proof'],
    ['Zygmund.Proofs.zygmundConjecture','Counting proof'],
    ['Zygmund.Proofs.zygmundConjectureBySlicing','Slicing proof']
  ]);
  const guides = read(path.join(root,'lean/Zygmund/Statements/RESULTS.json')).entries;
  const guideLinks = new Map();
  function register(name, heading, href) {
    heading = heading.replaceAll('$`','').replaceAll('`$','');
    if (!guideLinks.has(name)) guideLinks.set(name,[]);
    const links = guideLinks.get(name);
    if (!links.some(link => link.href === href)) links.push({name:heading,href,label:'Read in guide'});
  }
  for (const entry of guides) {
    const [guide,anchor] = entry.guide.split('#');
    const page = options.pages?.get(guide);
    const record = name => {
      if (page) register(name,entry.heading,page+'#'+anchor);
    };
    for (const result of entry.results ?? []) {
      const {statement, proofs} = result;
      record(statement);
      const t = targetByContract.get(statement);
      for (const proof of proofs) {
        const loc = locations.get(proof);
        if (loc) {
          if (lookup(proof).exact !== statement && t?.proof !== proof && !t?.proof?.endsWith(' => ' + proof)) {
            throw Error('Guide proof does not match the statement: ' + proof);
          }
          let label = 'Proof';
          if (proofs.length > 1) {
            label = routes.get(proof);
            if (!label) throw Error('Missing mathematical proof-route label: ' + proof);
            const guideFile = entry.guide.split('#')[0];
            const href = path.posix.relative(path.posix.dirname(guideFile),loc.file) + '#L' + loc.line;
            if (!fs.readFileSync(path.join(root,guideFile),'utf8').includes('['+label+']('+href+')')) {
              throw Error('Proof route differs from the published guide: ' + proof);
            }
          }
          record(proof);
          add(statement,loc,label);
        } else {
          // These guide entries select a clause from a theorem proving several bounds.
          const parent = withoutLast(proof);
          if (t?.proof !== proof && t?.proof !== '@' + statement + ' ' + parent) {
            throw Error('Unbound projection in guide: ' + proof);
          }
          add(statement,lookup(parent),'Proof in the full theorem');
          add(statement,application(t),'Checked target');
        }
      }
      if (result.rectangular_weight_variant) {
        record(result.rectangular_weight_variant);
        add(statement,lookup(result.rectangular_weight_variant),'Variant with rectangular weights',{variant:true});
      }
    }
    for (const route of entry.proof_routes ?? []) {
      lookup(route.proof);
      record(route.proof);
    }
  }

  // Use concrete Solution applications for projections, rather than claiming
  // that the full theorem and the projected clause have identical statements.
  for (const t of targets) {
    if (t.definition || forwards.has(t.contract)) continue;
    if (t.field || !locations.has(t.proof) && !t.proof.startsWith('fun ')) {
      const base = t.field ? t.proof.split(' ')[1] : withoutLast(t.proof);
      if (t.field && t.proof !== '@' + t.contract + ' ' + base) throw Error('Unknown field application: '+t.proof);
      add(t.contract,lookup(base),'Proof in the full theorem');
      add(t.contract,application(t),'Checked target');
      continue;
    }
    const proof = t.proof.replace(/^fun (?:\{\w+\} )+=> /,'');
    add(t.contract,lookup(proof),'Proof');
  }

  // Add standalone proofs with a compiler-resolved, unapplied specification
  // as their entire result type. This includes both original Lebesgue results.
  const direct = new Map();
  for (const proof of search) {
    if (!proof.exact || !apiData[proof.exact] || ambiguous.has(proof.name)) continue;
    if (!direct.has(proof.exact)) direct.set(proof.exact,[]);
    direct.get(proof.exact).push(proof);
  }
  for (const [statement, proofs] of direct) {
    if (!forwards.has(statement)) {
      for (const proof of proofs) add(statement,proof,proofs.length === 1 ? 'Proof' : leaf(proof.name));
    }
  }

  // Exact alternative names for the two multi-route statements have the same proofs.
  for (const loc of locations.values()) {
    if (loc.kind !== 'spec' || !loc.exact || !apiData[loc.name]) continue;
    const methods = (forwards.get(loc.exact) ?? []).filter(link => routes.has(link.name));
    if (methods.length > 1) {
      forwards.delete(loc.name);
      for (const link of methods) add(loc.name,lookup(link.name),link.label);
    }
  }
  const atStatement = new Map();
  for (const [statement, links] of forwards) {
    const loc = lookup(statement), key = locationKey(loc);
    if (!atStatement.has(key)) atStatement.set(key,[]);
    atStatement.get(key).push(...links);
  }
  // The definitions guide identifies its declarations by their exact source links.
  const definitions = 'lean/Zygmund/Statements/DEFINITIONS.md';
  if (options.pages?.has(definitions)) {
    let heading;
    for (const line of fs.readFileSync(path.join(root,definitions),'utf8').split('\n')) {
      if (line.startsWith('## ')) heading = line.slice(3);
      for (const match of line.matchAll(/\[`([^`]+)`\]\(([^)#]+)\#L(\d+)\)/g)) {
        const file = path.posix.join(path.posix.dirname(definitions),match[2]);
        const matches = [...locations.values()].filter(loc => loc.kind === 'spec' && loc.file === file &&
          loc.line === Number(match[3]) && leaf(loc.name) === match[1]);
        if (!heading || matches.length !== 1) throw Error('Unresolved definition guide link: '+match[0]);
        register(matches[0].name,heading,options.pages.get(definitions)+'#'+options.slug(heading));
      }
    }
  }
  const axiomBytes = fs.readFileSync(path.join(root,'verification/records/linux/solution-axioms.json'));
  if (digest(axiomBytes) !== pass.evidence_sha256['solution-axioms.json']) throw Error('Axiom record differs from the release receipt');
  const axioms = JSON.parse(axiomBytes);
  const verified = new Map(pass.proof_targets.map(name => {
    const target = pass.target_map[name];
    if (!target || !Array.isArray(axioms[name])) throw Error('Incomplete verification record for '+name);
    return [target.contract,{target:name,axioms:axioms[name]}];
  }));
  return {verified,guideLinks,forwards, reverse, atStatement, search, ambiguous, apiData, locations};
}

// Hrefs returned here are relative to the source page for file.
export function proofSourceLinks(nav, file, line) {
  const key = file + ':' + line, page = 'source/' + file + '.html';
  return [...nav.atStatement.get(key) ?? [], ...nav.reverse.get(key) ?? []]
    .map(link => ({...link, href:relative(page,link.href)}));
}

export function decorateProofApi(nav, apiRoot) {
  const modules = new Map();
  for (const name of new Set([...nav.forwards.keys(),...nav.guideLinks.keys()])) {
    if (!nav.apiData[name] || nav.apiData[name].sourceProof) continue;
    const links = [...nav.forwards.get(name) ?? [],...nav.guideLinks.get(name) ?? []];
    const file = nav.apiData[name].docLink.split('#')[0].replace(/^\.\//,'');
    if (!modules.has(file)) modules.set(file,new Map());
    modules.get(file).set(name,links);
  }
  for (const [file,entries] of modules) {
    const dest = path.join(apiRoot,file);
    let html = fs.readFileSync(dest,'utf8');
    // Remove only this generator's markup on a repeat build.
    html = html.replace(/<span class="proof-links">[\s\S]*?<\/span>/g,'');
    const found = new Set();
    function linksFor(name, afterSignature = false) {
      const links = entries.get(name);
      if (!links) return '';
      if (found.has(name)) throw Error('Duplicate declaration anchor: ' + name);
      found.add(name);
      const anchors = links.map(link => '<a href="' + escape(relative('api/'+file,link.href)) +
        '" title="' + escape(link.name) + '">' + escape(link.label) + '</a>');
      return '<span class="proof-links">' + (afterSignature ? '' : ' · ') + anchors.join(' · ') + '</span>';
    }
    html = html.replace(/(<div class="decl" id="([^"]+)"><div class="[^"]+"><div class="gh_link"><a [^>]*>source<\/a>)/g,
      (all,opening,name) => opening + linksFor(name));
    html = html.replace(/(<li id="([^"]+)" class="structure_field"><div class="structure_field_info">[\s\S]*?<\/div>)/g,
      (all,signature,name) => signature + linksFor(name,true));
    for (const name of entries.keys()) if (!found.has(name)) throw Error('Missing API anchor for proof: ' + name);
    fs.writeFileSync(dest,html);
  }
  const index = path.join(apiRoot,'declarations/declaration-data.bmp');
  const data = read(index);
  for (const [name,value] of Object.entries(data.declarations)) {
    if (value.sourceProof) delete data.declarations[name];
  }
  for (const loc of nav.search) {
    const mod = loc.file.slice(5,-5).replaceAll('/','.');
    const key = nav.ambiguous.has(loc.name) ? loc.name + ' (' + mod + ')' : loc.name;
    if (!data.declarations[key]) {
      data.declarations[key] = {kind:'theorem',docLink:'../'+sourcePage(loc),sourceProof:true};
    }
  }
  fs.writeFileSync(index,JSON.stringify(data));
}

// Collect statement references for a proof module, retaining exact source lines.
export function proofModuleStatements(nav,file) {
  const results = new Map();
  for (const [key,links] of nav.reverse) {
    const split = key.lastIndexOf(':');
    if (key.slice(0,split) !== file) continue;
    const line = Number(key.slice(split+1));
    for (const link of links) {
      if (!results.has(link.name)) results.set(link.name,{
        ...link, href:relative('source/' + file + '.html',link.href), lines:[]
      });
      const lines = results.get(link.name).lines;
      if (!lines.includes(line)) lines.push(line);
    }
  }
  return [...results.values()].sort((a,b) => a.lines[0] - b.lines[0]);
}
