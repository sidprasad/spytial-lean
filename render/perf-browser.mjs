import { fileURLToPath } from 'node:url';
import { chromium } from '@playwright/test';

const harness = fileURLToPath(new URL('./dist/harness.js', import.meta.url));

async function timeLayout(page, props) {
  await page.setContent('<div id="root"></div>');
  await page.evaluate(props => {
    window.__CASE__ = props;
    let start;
    window.__spytialBeforeMount = () => { start = performance.now(); };
    document.addEventListener('layout-complete', () => {
      window.__layoutMs = performance.now() - start;
    }, { capture: true, once: true });
    document.addEventListener('layout-error', event => {
      if (event.detail?.fatal) window.__layoutError = event.detail.message || 'Layout failed';
      else window.__layoutDiagnostic = true;
    }, true);
  }, props);
  await page.addScriptTag({ path: harness });
  const result = await page.waitForFunction(() => {
    const error = window.__layoutError || document.querySelector('.spytial-error')?.textContent;
    if (error) throw new Error(error);
    // A constraint conflict is a valid widget result, but not a normal layout sample.
    if (window.__layoutDiagnostic || document.querySelector('.spytial-layout-error') ||
        window.__spytialEvents.includes('constraint-error')) {
      return { layoutStatus: 'diagnostic', layoutMs: null };
    }
    if (window.__spytialEvents.includes('layout-generation-error')) throw new Error('Layout failed');
    if (Number.isNaN(window.__layoutMs)) throw new Error('Rebuild the harness with lake build renderHarnessJs');
    if (window.__layoutMs !== undefined) return { layoutStatus: 'ok', layoutMs: window.__layoutMs };
  }, null, { timeout: 60_000 });
  return result.jsonValue();
}

export async function launchRenderer() {
  const browser = await chromium.launch({ headless: true });
  return {
    async measure(props) {
      if (props.diagnosis) return { layoutStatus: 'diagnosis', layoutMs: null };
      const page = await browser.newPage({ viewport: { width: 1300, height: 1000 } });
      try {
        return await Promise.race([
          new Promise((_, reject) => page.once('pageerror', reject)),
          timeLayout(page, props),
        ]);
      } finally {
        await page.close();
      }
    },
    async close() { await browser.close(); },
  };
}
