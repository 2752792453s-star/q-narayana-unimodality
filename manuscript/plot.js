(()=>{
const $=s=>document.getElementById(s)
const query=['m','a','b']
const defaults=[3,1,1]
for(let i=0;i<3;i++){
  const e=$(query[i])
  for(let j=0;j<=12;j++)e.add(new Option(j,j))
  e.value=defaults[i]
  e.addEventListener("change",draw)
}
function row(m,a,b){
 const d=m*m+2*a*b
 const p=Array(d+1).fill(0n)
 p[0]=1n
 function step(x,y){
   for(let j=d;j>=x;j--)p[j]-=p[j-x]
   for(let j=y;j<=d;j++)p[j]+=p[j-y]
 }
 for(let i=1;i<=m;i++)step(m+i,i)
 for(let j=1;j<=b;j++){step(a+j,j);step(m+a+j,m+j)}
 return p
}
function draw(){
 const [m,a,b]=query.map(key=>Number($(key).value))
 const arr=row(m,a,b)
 const peak=arr.reduce((a,v)=>v>a?v:a,0n),max=Number(peak)
 const bars=arr.length, w=(600/bars), left=13
 const f=bars<=17?17:bars<=30?13:10
 const plateau=arr.filter(x=>x===peak).length
 let svg='<path d="M13 158 H613" stroke="#b0c8c7"/><path d="M313 24 V158" stroke="#95b7b4" stroke-dasharray="3,4"/>'
 for(let i=0;i<bars;i++){
    const h=Number(arr[i])/max*119, x=left+(i+.5)*w, width=Math.min(w*(bars<35?.73:.90),100)
    const color=arr[i]===peak?"#b95329":"#187f76"
    svg+='<rect x="'+(x-width/2)+'" y="'+(158-h)+'" width="'+width+'" height="'+h+'" rx="'+Math.min(width*.1,3)+'" fill="'+color+'"><title>q^'+i+' · '+arr[i]+'</title></rect>'
    if(bars<=30&&String(arr[i]).length*f*.58 < w*.98)svg+='<text x="'+x+'" y="'+(149-h)+'" text-anchor="middle" font-size="'+f+'" font-weight="650" fill="'+color+'">'+arr[i]+'</text>'
 }
 if(bars<=20){for(let i=0;i<bars;i++){const x=left+(i+.5)*w;svg+='<text x="'+x+'" y="175" text-anchor="middle" font-size="11.5" fill="#556d76">'+i+'</text>'}}
 $('bars').innerHTML=svg
 $('summary').textContent='n = '+(m+a+b)+'，k₀ = '+a+'　·　共 '+bars+' 项，最高系数 '+peak+'，连续出现 '+plateau+' 次'
 $('values').textContent=arr.join('，')
}
$('reset').onclick=()=>{query.forEach((key,i)=>$(key).value=defaults[i]);draw()}
draw()
$('static').innerHTML=$('bars').innerHTML
})();
