// Apply the project color choice before the first paint. SPDX-License-Identifier: Apache-2.0
(() => {
  const key = 'zygmund-reader-theme';
  const valid = value => ['dark', 'light', 'system'].includes(value);
  const root = document.documentElement;
  let choice = 'system';
  try {
    const saved = localStorage.getItem(key);
    if (valid(saved)) choice = saved;
  } catch { /* Storage is optional for system and in-page choices. */ }

  function apply(value) {
    choice = valid(value) ? value : 'system';
    root.dataset.readerTheme = choice;
    const control = document.getElementById('reader-theme');
    if (control) control.value = choice;
  }
  apply(choice);
  // The module sidebar is an independent, same-origin HTML document.
  if (window !== window.parent) {
    try { apply(parent.document.documentElement.dataset.readerTheme || choice); } catch {}
  }

  window.addEventListener('storage', event => {
    if (event.key === key || event.key === null) apply(event.newValue);
  });
  window.addEventListener('message', event => {
    if (event.source === parent && window !== parent && valid(event.data?.readerTheme)) {
      apply(event.data.readerTheme);
    }
  });
  document.addEventListener('DOMContentLoaded', () => {
    const control = document.getElementById('reader-theme');
    if (!control) return;
    control.value = choice;
    control.closest('label').hidden = false;
    control.addEventListener('change', () => {
      apply(control.value);
      try { localStorage.setItem(key, choice); } catch {}
      for (const frame of document.querySelectorAll('iframe.navframe')) {
        frame.contentWindow?.postMessage({readerTheme: choice}, '*');
      }
    });
  });
})();
