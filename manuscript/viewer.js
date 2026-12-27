
;(()=>{
 const nav=document.getElementById("toc"),btn=document.querySelector(".tocbtn"),sections=Array.from(document.querySelectorAll("article"))
 const links=Array.from(nav.querySelectorAll("a"))
 const menu=show=>{nav.classList.toggle("open",show);btn.setAttribute("aria-expanded",String(show));btn.textContent=show?"收起":"目录"}
 btn.onclick=()=>menu(!nav.classList.contains("open"))
 document.addEventListener('click',e=>{if(!btn.contains(e.target)&&(!nav.contains(e.target)||e.target.closest("a")))menu(false)})
 document.addEventListener('keydown',e=>{if(e.key==='Escape')menu(false)})
 let last=-1,scheduled=false
 function spy(){
   let n=0;for(let i=0;i<sections.length;i++){if(sections[i].getBoundingClientRect().top<=innerHeight*.35)n=i}
   if(last!==n){
     links.forEach((a,i)=>{a.classList.toggle('active',i===n);if(i===n)a.setAttribute("aria-current","page");else a.removeAttribute("aria-current")})
     if(innerWidth>1280){let a=links[n];if(a.offsetTop<nav.scrollTop+10||a.offsetTop>nav.scrollTop+nav.clientHeight-30)nav.scrollTo({top:Math.max(0,a.offsetTop-nav.clientHeight/3)})}
     last=n
   }
   scheduled=false
 }
 window.addEventListener('scroll',()=>{if(!scheduled){scheduled=true;requestAnimationFrame(spy)}},{passive:true})
 spy()
 window.fitPaper=function(){
  const out=[]
  for(const [idx,m] of Array.from(document.querySelectorAll('main')).entries()){
   const eq=Array.from(m.querySelectorAll('.eq'))
   const update=fs=>{
    m.style.fontSize=fs+'px'
    for(const e of eq)e.style.fontSize='1em'
    let factors=[]
    for(const e of eq){
     const h=e.querySelector('.katex-html'),tag=h.querySelector('.tag')
     let w=0
     for(const b of h.children)if(!b.classList.contains("tag"))w+=b.getBoundingClientRect().width
     if(tag)w+=2*tag.getBoundingClientRect().width+14
     factors.push(Math.min(1,(e.clientWidth-4)/Math.max(1,w)))
    }
    eq.forEach((e,i)=>e.style.fontSize=factors[i].toFixed(4)+'em')
    const rem=m.getBoundingClientRect().bottom-m.lastElementChild.getBoundingClientRect().bottom
    return {rem,minimum:Math.min(...factors,1)}
   }
   let a=125,b=181
   while(a<b-1){let c=Math.floor((a+b)/2);if(update(c/10).rem>=14)a=c;else b=c}
   const fs=a/10,v=update(fs)
   out.push({page:idx+1,fs,bottom:Math.floor(v.rem),eq:Math.floor(100*v.minimum),extra:m.scrollWidth-m.clientWidth})
  }
  return out
 }
 window.matchMedia('print').addEventListener('change',event=>{
   if(event.matches)window.fitPaper()
   else for(const x of document.querySelectorAll('main,.eq'))x.style.fontSize=''
 })
})()

