"""Test the offline article, embedded Lean sources, links and graph without a network."""
from pathlib import Path
import hashlib,json,os,sys,math
from playwright.sync_api import sync_playwright
v=Path(__file__).resolve().parent
project=v.parent
audit=json.loads((project/'evidence/success.json').read_text(encoding='utf8'))
refs=json.loads((v/'references.json').read_text(encoding='utf8'))
(v/'qa').mkdir(exist_ok=True)
if not __debug__:raise RuntimeError('Run without -O')
uri=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else v/'paper.html'
chrome=Path(os.environ.get('LOCALAPPDATA','.'))/'Google/Chrome/Application/chrome.exe'
def digest(buf):return hashlib.sha256(buf).hexdigest()
with sync_playwright() as pw:
    b=pw.chromium.launch(headless=True,executable_path=str(chrome) if chrome.is_file() else None,args=['--disable-sync','--disable-background-networking'])
    p=b.new_page(viewport={"width":1440,"height":1080},offline=True,accept_downloads=True)
    errors=[]
    p.on('pageerror',lambda err:errors.append(str(err)))
    p.on('request',lambda req:errors.append(req.url[:100]) if req.url.startswith(('http:','https:')) else None)
    p.set_default_timeout(6500)
    p.goto(uri.as_uri(),wait_until='load')
    p.evaluate("document.fonts.ready")
    payload=json.loads(p.locator('#lean-src').text_content())
    sources=payload['sources']
    assert payload["references"]==refs
    assert {k:digest(v.encode()) for k,v in sources.items()}==audit["sources_sha256"]
    assert p.locator('button.linkLean').count()==28
    assert p.locator('main .eq .tag').count()==24
    assert p.locator('main').count()==28
    assert all('**' not in t for t in p.locator('main').all_text_contents())
    print("SOURCES_OK",len(sources),"matching Lean files. Equations (1)-(24).")
    print("CROSS_REFERENCES",p.evaluate(r"""()=>{
        let count=0
        const refs=JSON.parse(document.getElementById('lean-src').textContent).references
        const dlg=document.getElementById('lean-dialog')
        for(const [i,b] of [...document.querySelectorAll('.linkLean')].entries()){
            b.click()
            const choices=[...document.querySelectorAll('#ld-nav button')]
            if(choices.length!==refs[i].length||!dlg.open)throw Error("Missing links "+i)
            for(const [j,c] of choices.entries()){
             c.click()
             const [label,k,file,n]=refs[i][j]
             if(c.textContent!==label||c.getAttribute('aria-pressed')!=='true')throw Error("Wrong proof button "+k)
             if(document.getElementById('ld-id').textContent!==k||document.getElementById('ld-path').textContent!==file+'  ·  第 '+n+' 行')throw Error("Wrong reference "+k)
             let box=document.getElementById('ld-code'),line=box.querySelector('.selected')
             if(!line||!line.textContent.includes(k.split('.').at(-1))||line.dataset.l!=n)throw Error("Wrong selection "+k)
             const a=box.getBoundingClientRect(),r=line.getBoundingClientRect()
             if(r.top<a.top-2 || r.bottom>a.bottom+2)throw Error("Scroll issue "+k)
             count++
            }
            dlg.close()
        }
        return count
    }"""))
    p.wait_for_function("!document.documentElement.classList.contains('reading-lean')")
    p.locator('#s2 .linkLean').click()
    p.locator('#ld-search').fill('in_full')
    assert p.locator('#ld-path').inner_text().startswith('Narayana.lean')
    with p.expect_download() as evt:p.locator('#ld-save').click()
    file=evt.value
    assert file.suggested_filename=='Narayana.lean' and digest(file.path().read_bytes())==audit['sources_sha256']['Narayana.lean']
    p.screenshot(path=str(v/'qa'/'source-desktop.png'))
    p.keyboard.press('Escape')
    p.wait_for_function("!document.querySelector('#lean-dialog').open")
    for width in (390,320):
        p.set_viewport_size({'width':width,'height':810})
        p.locator('#s28 .linkLean').click()
        assert p.locator('#ld-id').inner_text()=='Narayana.in_full'
        p.locator('#ld-nav button').last.click()
        assert p.locator('#ld-id').inner_text().endswith("strict_of_series")
        assert p.evaluate("Math.abs(document.getElementById('lean-dialog').clientWidth-document.getElementById('lean-dialog').scrollWidth)<3")
        if width==390:p.screenshot(path=str(v/'qa'/'source-mobile.png'))
        p.locator('.ld-close').click()
    assert not errors, errors
    print("SAVE_OK: search, offline download hash, Escape, mobile, no requests.")
    # Test every choice in the graph with exact, independent polynomial arithmetic.
    actual=p.evaluate(r"""()=>{
      const out=[], $=n=>document.getElementById(n)
      for(let m=0;m<=12;m++)for(let a=0;a<=12;a++)for(let b=0;b<=12;b++){
        $('m').value=m;$('a').value=a;$('b').value=b;$('b').dispatchEvent(new Event('change'))
        out.push([m,a,b,$('values').textContent,$('bars').querySelectorAll('rect').length])
      }
      $('reset').click()
      return out
    }""")
    for m,a,bb,vals,count in actual:
        d=m*m+2*a*bb
        co=list(map(int,vals.split("，")))
        assert len(co)==d+1==count and co==co[::-1] and co[0]==1
        assert all(co[i]>=co[i-1] for i in range(1,d//2+1))
        if m*a*bb:
            assert [i for i in range(1,d//2+1) if co[i]==co[i-1]]==([5] if (m,a,bb)==(3,1,1) else [])
        # Independent coefficient comparison using cross multiplication.
        def shift_mul(p,group):
            p=list(p)
            for h in group:
                for i in range(1,h+1):
                    p+=[0]*i
                    for j in range(len(p)-1,i-1,-1):p[j]-=p[j-i]
            return p
        assert shift_mul(co,[m,a,bb,m+a,m+bb])==shift_mul([1],[2*m,a+bb,m+a+bb])
    print('PLOT_OK',len(actual),'coefficient arrays satisfy the factorial identity')
    assert not errors,errors
    b.close()
