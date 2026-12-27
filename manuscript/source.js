;(()=>{
 const id=x=>document.getElementById('ld-'+x)
 const {references,sources}=JSON.parse(document.getElementById('lean-src').textContent)
 const dlg=document.getElementById('lean-dialog'),entry=id('search'),list=id('files'),view=id('code'),nav=id('nav')
 const hits=[],docs=[],kw=/^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|noncomputable|protected|local|partial)\s+)*(def|abbrev|theorem|lemma|structure|inductive|class|instance)\s+([^\s:({\[]+)/
 for(const [file,content] of Object.entries(sources)){
    docs.push([file,file,1])
    content.split('\n').forEach((s,i)=>{const m=s.match(kw);if(m)hits.push([m[2],file,i+1])})
 }
 const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;')
 let active='',line=1,choices=[]
 function render(name,n=1,key=''){
   if(name!==active){
     active=name
     const items=sources[name].trimEnd().split('\n')
     view.innerHTML=items.map((s,i)=>{
       const comment=/^\s*(--|\/-)/.test(s)?' comment':''
       let v=esc(s).replace(/^(\s*(?:(?:private|noncomputable|protected|local)\s+)*)(theorem|lemma|def|import|structure|namespace|end|variable|abbrev|open|instance)(\s|$)/,'$1<b>$2</b>$3')
       return '<span class="ld-line'+comment+'" data-l="'+(i+1)+'">'+(v||' ')+'</span>'
     }).join('')
   }
   line=n
   const hit=view.children[n-1]
   view.querySelector('.selected')?.classList.remove('selected')
   hit.classList.add('selected')
   id('id').textContent=key||name
   id('path').textContent=name+'  ·  第 '+n+' 行'
   for(const b of nav.children)b.setAttribute('aria-pressed', String(b.dataset.key===key))
   view.scrollLeft=0
   view.scrollTop=Math.max(0,hit.offsetTop-view.clientHeight*.15)
 }
 function seek(update){
    const q=entry.value.trim().toLowerCase()
    const term=q.split('.').at(-1)
    const rank=x=>x[0].toLowerCase()===term?0:x[0].toLowerCase().endsWith('.'+term)?1:x[1]===active?2:3
    choices=q?[...hits,...docs].filter(([n,f])=>n.toLowerCase().includes(term||q)||f.toLowerCase().includes(q)).sort((x,y)=>rank(x)-rank(y)).slice(0,350):docs
    list.replaceChildren()
    choices.forEach(([n,f,i],j)=>list.add(new Option(n===f?f:n+' · '+f.split('/').at(-1)+' · '+i,j)))
    if(!choices.length)list.add(new Option('没有匹配的声明','-1'))
    if(q&&choices.length&&update){const [n,f,i]=choices[0];render(f,i,n)}
    if(!q)list.selectedIndex=docs.findIndex(z=>z[1]===active)
 }
 function openOnPage(i){
    id('title').textContent='第 '+String(i+1).padStart(2,'0')+' 页　'+document.querySelector('#s'+(i+1)+' h1').innerText
    nav.replaceChildren()
    for(const [label,key,file,n] of references[i]){
       const b=document.createElement('button')
       b.textContent=label;b.title=key;b.dataset.key=key
       b.onclick=()=>{entry.value='';render(file,n,key);seek(false)}
       nav.append(b)
    }
    dlg.showModal()
    document.documentElement.classList.add('reading-lean')
    nav.children[0].click()
    if(innerWidth>750)entry.focus({preventScroll:true})
 }
 for(const b of document.querySelectorAll('.linkLean'))b.onclick=()=>openOnPage(+b.dataset.for)
 entry.addEventListener('input',()=>seek(true))
 list.onchange=()=>{const z=choices[list.selectedIndex];if(z)render(z[1],z[2],z[0])}
 dlg.querySelector('.ld-close').onclick=()=>dlg.close()
 dlg.addEventListener("close",()=>document.documentElement.classList.remove('reading-lean'))
 dlg.addEventListener("click",e=>{if(e.target===dlg)dlg.close()})
 id("save").onclick=()=>{
   const url=URL.createObjectURL(new Blob([sources[active]],{type:'text/plain;charset=utf-8'}))
   const a=document.createElement('a');a.download=active.split('/').at(-1);a.href=url;a.click()
   setTimeout(()=>URL.revokeObjectURL(url),1200)
 }
})()
