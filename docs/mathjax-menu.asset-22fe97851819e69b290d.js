// SPDX-License-Identifier: Apache-2.0
// MathJax 3.2.2's equation menu rerenders synchronously. On first use,
// the accessibility explorer can request a retry while its speech data loads.
(() => {
  const config = window.MathJax;
  config.startup = {
    ...config.startup,
    ready() {
      const startup = MathJax.startup;
      startup.extendHandler(handler => {
        handler.documentClass = class extends handler.documentClass {
          rerender(start) {
            try {
              return super.rerender(start);
            } catch (error) {
              if (!error.retry) throw error;
              error.retry
                .then(() => MathJax._.mathjax.mathjax.handleRetriesFor(() => this.render()))
                .catch(error => console.error('MathJax could not finish the equation menu update.', error));
              return this;
            }
          }
        };
        return handler;
      }, 100);
      startup.defaultReady();
    }
  };
})();
