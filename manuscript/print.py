"""Render the local offline manuscript and inspect its printed geometry. Python + Playwright."""
from pathlib import Path
from playwright.sync_api import sync_playwright
import os, json, sys, argparse

here = Path(__file__).resolve().parent
def render(browser_path, test):
    with sync_playwright() as pw:
        errors = []
        browser = pw.chromium.launch(headless=True,executable_path=browser_path,
            args=["--disable-background-networking","--disable-sync","--no-first-run"])
        page = browser.new_page(viewport={"width":1440,"height":1200},offline=True)
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.on("console", lambda m: errors.append(m.text[:200]) if m.type=="error" else None)
        page.emulate_media(media='print')
        page.goto((here/'paper.html').as_uri(), wait_until='load')
        page.evaluate("document.fonts.ready")
        pages = page.evaluate("fitPaper()")
        page.evaluate("document.fonts.ready")
        sizes = page.evaluate("fitPaper()")
        geom=page.evaluate(r"""()=>{const issues=[]
        for(const [i,m] of Array.from(document.querySelectorAll('main')).entries()){
            const r=m.getBoundingClientRect()
            for(const el of m.querySelectorAll('th,td,.base,.tag,pre,code,svg,p,strong,h1,h2,.sub')){
              if(el.closest('.katex-mathml')) continue
              const b=el.getBoundingClientRect()
              if(b.width && (b.left<r.left-2 || b.right>r.right+2 || b.bottom>r.bottom-2)) issues.push([i+1,el.className?.baseVal||String(el.className),el.textContent.slice(0,20),Math.round(b.left-r.left),Math.round(b.right-r.right),Math.round(b.bottom-r.bottom)])
            }
            for(const el of m.querySelectorAll('.eq .tag')){const t=el.getBoundingClientRect(),q=el.parentElement
              for(const e of q.children){if(e!==el&&e.getBoundingClientRect().right>t.left-2)issues.push([i+1,"tag collision",el.textContent])}
            }
        }
        return issues}""")
        print("Page : font in px / free bottom px / minimum display scale in %")
        for start in range(0,len(sizes),4):
            print('   '.join(f"{v['page']:02}:{v['fs']:4.1f}/{v['bottom']:3}/{v['eq']:3}" for v in sizes[start:start+4]))
        print("Print geometry:",len(geom),geom[:8])
        page.pdf(path=str(here/'paper.pdf'),prefer_css_page_size=True,print_background=True,outline=True,tagged=True)
        if test:
            for width in [1440, 1050, 815, 390, 320]:
                page.emulate_media(media='screen')
                page.set_viewport_size({"width":width,"height":1000})
                page.evaluate("document.fonts.ready")
                out=page.evaluate(r"""()=>{let off=(s)=>[...document.querySelectorAll(s)].filter(el=>el.scrollWidth>el.clientWidth+2).map(el=>[el.closest('.sheet')?.id,el.scrollWidth-el.clientWidth,el.textContent.slice(0,28)]);return {body:document.documentElement.scrollWidth,main:off('article,main,p,.sub,aside,blockquote,footer,header,h1,h2,pre'),wide:off('.eq,.wide').length}}""")
                print("Screen",width,out["body"],"horizontal local scroll",out["wide"],"layout",out["main"][:5])
                if out["body"]>width+1 or out["main"]:errors.append(f"Layout {width}: {out}")
                if width in (1440,390):page.screenshot(path=str(here/f'screen-{width}.png'))
                if width==390:
                    page.locator('.tocbtn').click()
                    page.locator('#toc a[href="#s26"]').click()
                    page.wait_for_function("location.hash==='#s26' && Math.abs(document.getElementById('s26').getBoundingClientRect().top)<55",timeout=3000)
                    assert not page.locator("#toc").is_visible()
                    page.locator("#s26 header a").click()
                    page.wait_for_function("location.hash==='#s1' && Math.abs(document.getElementById('s1').getBoundingClientRect().top)<55",timeout=3000)
            assert page.locator('#values').inner_text()=='1，2，3，5，7，7，7，7，5，3，2，1'
            page.select_option("#a","2"); page.select_option("#b","3");page.select_option("#m","4")
            assert page.locator('#values').inner_text()=='1，2，5，9，16，24，37，50，67，83，101，114，128，134，138，134，128，114，101，83，67，50，37，24，16，9，5，2，1'
            page.locator('#reset').click()
            assert page.locator('#values').inner_text()=='1，2，3，5，7，7，7，7，5，3，2，1'
            assert page.locator('.katex-error').count()==0
            assert not page.evaluate("""()=>[...document.querySelectorAll('a[href^="#"]')].filter(e=>!document.getElementById(e.hash.slice(1))).map(e=>e.hash)""")
        browser.close()
        (here/'layout.json').write_text(json.dumps(dict(print=sizes,geometry=geom,errors=errors),ensure_ascii=False,indent=2),encoding='utf8')
        if any(x['bottom']<5 or x['extra']>1 for x in sizes) or geom or errors:
            print('Inspect layout.json:',len(errors),str(errors)[:500])
            sys.exit(1)
        print('RENDER_OK',len(sizes))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--browser",help="explicit Chrome/Chromium executable")
    ap.add_argument("--test",action="store_true",help="also inspect mobile layout and controls")
    args=ap.parse_args()
    pre=Path(os.environ.get("LOCALAPPDATA","."))/"Google/Chrome/Application/chrome.exe"
    render(args.browser or (str(pre) if pre.is_file() else None),args.test)
