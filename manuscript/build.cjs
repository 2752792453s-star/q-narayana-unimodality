'use strict'
const fs=require('fs'),path=require('path'),katex=require('katex')
const read=x=>fs.readFileSync(path.resolve(__dirname,x),'utf8').replace(/\r\n?/g,'\n')
const dist=path.dirname(require.resolve('katex'))
const css=read(path.join(dist,'katex.min.css')).replace(/src:url\((fonts\/[^)]*\.woff2)\)[^;}]+/g,
 (_,f)=>'src:url("data:font/woff2;base64,'+fs.readFileSync(path.join(dist,f)).toString('base64')+'") format("woff2")')
const proof=fs.readdirSync(__dirname).filter(n=>/^\d\d-.*\.md$/.test(n)).sort().map(n=>read(n).trim()).join('\n\n---\n\n')
const parts=proof.split(/\n\n---\n\n/g)
if(parts.length!==28) throw Error('Page count '+parts.length)
const data=read('../reproduction/audit_wings.py')
const tables=Object.fromEntries([...data.matchAll(/^(\w+) = rows\(\d+, \d+, """\n([^"]+)"""\)/mg)].map(m=>[m[1],m[2].trim().split('\n').map(row=>row.trim().split(/\s+/))]))
const byName=Object.keys(tables)
if(!['CLOSE','WINDOWS','GRID','NEAR','MID_TRANSITION','DEEP_TRANSITION','BRIDGE','FAR'].every(n=>byName.includes(n)))throw Error('Incomplete table source')
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;')
const tex=(s,b=false)=>katex.renderToString(s,{displayMode:b,throwOnError:true,output:'htmlAndMathml',trust:false,strict:'error'})
const code=s=>'<code>'+esc(s)+'</code>'
const atoms=s=>s.split(/(\$[^$]+\$[，。、。？！）]?|\x60[^\x60]+\x60)/g).map(a=>a.startsWith('$')?'<span class="mathrun">'+tex(a.slice(1,a.lastIndexOf('$')))+a.slice(a.lastIndexOf('$')+1)+'</span>':a.startsWith('\x60')?code(a.slice(1,-1)):esc(a).replace(/\*\*(.+?)\*\*/g,'<strong>$1</strong>').replace(/\[([1-3])(，[^\]]*)?\]/g,(t,n,desc)=>'<a class="cite" href="#ref'+n+'">'+t+'</a>')).join('')
const inline=s=>s.split(/(\*\*[^*]+\*\*)/g).map(x=>x.startsWith('**')?'<strong>'+atoms(x.slice(2,-2))+'</strong>':atoms(x)).join('')
const interval=([a,b])=>'['+a+', '+b+']'
const jump=(i,s)=>'<a href="#s'+i+'">'+s+'</a>'
const records=new Map()
const tableHTML=(head,rows,cls='')=>'<div class="wide '+cls+'"><table><thead><tr>'+head.map(s=>'<th>'+inline(s)+'</th>').join('')+'</tr></thead><tbody>'+rows.map(row=>{if(row.length!==head.length)throw Error('table length '+JSON.stringify(row));return '<tr>'+row.map(v=>'<td>'+(/\<a href=/.test(v)?v:inline(v))+'</td>').join('')+'</tr>'}).join('')+'</tbody></table></div>'
const table=(head,rows,cls='')=>{const h=tableHTML(head,rows,cls);records.set(h,[head,rows]);return h}
const bandHead=['$[p,v]$','$\\eta$','$C$','$\\sigma$','$E$']
const band=t=>table(bandHead,t.map(v=>[interval(v),...v.slice(2)]),'numbers')
const src=require('./source.cjs')
const widgets={
 ...require('./figures.cjs'),
 map:table(['条件','要查的范围','位置'],[
  ['$m=0$ 或 $ab=0$','用高斯二项式处理边界',jump(5,'05–06')],
  ['$m,a,b\\ge1$','交换 $a,b$ 并归纳到 $1\\le b\\le a\\le A_m$',jump(3,'03–06')],
  ['$1\\le m\\le107$','全查三角区域，$A_m=\\max(63,m-1)$',jump(7,'07')],
  ['$m\\ge108$，$k<1765$','只需 $1\\le b\\le a<m$，用固定整数表',jump(8,'08')],
  ['$m\\ge108$，$k\\ge1765$','同一区域，选半径，再按四种情形估计',jump(9,'09–26')]
 ],'map'),
 counts:table(['$m$','$(m,a)$ 行数','三元组数','左半段相邻步数'],[
  ['1 至 64','4,032','129,024','222,910,464'],['65 至 107','3,655','160,476','983,167,562'],
  ['合计','7,687','289,500','1,206,078,026']
 ],'total'),
 core:table(['$u$','$w$','$r$','$\\gamma$','$g_0$','$c$','$t_0$','$\\beta$','$g$'],[
  ...tables.CLOSE.map(v=>[interval(v),v[2],'1.5','0.62','0.96',v[5],'0.6',v[6],'0.56']),
  ['[2, 6.5]','216','2','0.51','1.16','3.72','0.38','0.15','0.48'],
  ['$[6.5,\\infty)$','252','2','0.51','1.16','3.83','0.38','0.149','0.52']
 ],'numbers'),
 close:table(['$[l,c_1]$','$W$ 下界 $w$','$S$ 下界 $r$','$S/W$ 下界 $\\rho$'],tables.CLOSE.map(v=>[interval(v),...v.slice(2,5)]),'numbers'),
 near:table(['$u$ 区间','$[p,v]$','$K$','$C$','$\\eta$','$\\sigma$','$E$'],tables.NEAR.map(v=>[interval(v),interval(v.slice(4)),...v.slice(6)]),'numbers near'),
 windows:table(['$[l,q_1]$','$K$','$A_0$','$\\eta$'],tables.WINDOWS.map(v=>[interval(v),...v.slice(2,5)]),'numbers windows'),
 grid:table(['$[U,V]$','$S_*$','$1000d_0$ 至 $1000d_5$','$1000d_6$ 至 $1000d_{11}$'],tables.GRID.map(v=>[interval(v),v[2],v.slice(3,9).join(' '),v.slice(9).join(' ')]),'numbers grid'),
 mid:band(tables.MID_TRANSITION),
 deep:band(tables.DEEP_TRANSITION),
 bridge:table(['$[p,v]$','$c$','$q_0$','$g_1$','$g_2$','$\\eta$','$E$'],tables.BRIDGE.map(v=>[interval(v),...v.slice(2,8)]),'numbers'),
 far:table(['$u$ 区间','$R_0$','$K$','$e^{-u}$ 上界','$\\eta$','$\\sigma$'],tables.FAR.map(v=>[v[1]==='0'?'$[3.35,\\infty)$':interval(v),...v.slice(2)]),'numbers'),
 budget:table(['区域','$u$ 的范围','相应下界','余量','页码'],[
  ['中心','$(0,0.86)$','$0.18-0.05-0.05$','$>0.08$',jump(11,'11–15')],
  ['近翼','$[0.86,2]$','$0.56-0.44-0.09$','$\\ge0.03$',jump(18,'18–20')],
  ['中翼','$[2,6.5]$','$0.48-0.25-0.14-0.035$','$\\ge0.055$',jump(21,'21–25')],
  ['深翼','$[6.5,\\infty)$','$0.52-0.15-0.14-0.035$','$\\ge0.195$',jump(21,'21–25')]
 ],'budget'),
 python:'<pre>python audit_center.py\npython audit_wings.py\npython audit_integer.py --full --jobs 4</pre>',
 routes:table(['核对内容','Lean 入口或记录'],[
  ['原猜想和完整陈述','conjecture1　/　in_full'],
  ['严格性和峰位','strict_original　/　peak_positions'],
  ['居中展开、归纳','P_pfaff　/　strict_expand'],
  ['有限计算、低次项','Word.checked　/　Start.lower_proof'],
  ['中心与三段圆周估计','large_core　/　positive_circle'],
  ['公理、依赖、内核回放','Audit.log　/　Trace.log　/　ReplayProof.log']
 ],'routes'),
 refs:'<ol class="reflist">'+[
  ['A. Rodelet–Causse, L. Tevlin','q-Super Catalan Numbers: Combinatorial Identities, Generating Functions, and Narayana Refinements','2505.09821','式 (87)、命题 16 和第 6.4 节猜想 1，编号依预印本。'],
  ['A. Schilling, S. O. Warnaar','A Generalization of the q-Saalschütz Sum and the Burge Transform','math/9909044','式 (1.3)。第 4 页给出了所需特例的直接证明。'],
  ['I. Pak, G. Panova','Strict Unimodality of q-Binomial Coefficients','1306.5085','定理 1。第 5 页从小矩形和核向量乘积重新推出该结论。']
 ].map(([a,t,n,d],i)=>'<li id="ref'+(i+1)+'">'+a+'. <em>'+t+'</em>. <a href="https://arxiv.org/abs/'+n+'">arXiv '+n+'</a><span class="rel">'+d+'</span></li>').join('')+'</ol>'
}
widgets.arcmap='<div class="fig"><svg viewBox="0 0 660 108" role="img" aria-label="中翼与深翼的四段积分示意图，未按长度比例绘制"><rect fill="#f4f8f8" width="660" height="108" rx="5"/><g font-size="13.5" text-anchor="middle" fill="#395961">'+
[[138,'主段'],[286,'过渡弧'],[437,'中间弧'],[577,'远弧']].map(([x,s])=>'<text x="'+x+'" y="20">'+s+'</text>').join('')+
[43,80].map((y,j)=>'<text x="33" y="'+(y+4)+'" font-weight="600">'+(j?'深翼':'中翼')+'</text>'+
[72,204,368,508,640].map((x,i)=>'<circle cx="'+x+'" cy="'+y+'" r="3.8" fill="'+(i===0?'#00746d':'#194a64')+'"/><text x="'+x+'" y="'+(y+19)+'">'+['0','0.38',j?'0.7':'π/u','π','πM'][i]+'</text>').join('')+
'<path d="M72 '+y+'H204" stroke="#00746d" stroke-width="4.3"/><path d="M204 '+y+'H368" stroke="#b75c31" stroke-width="2.8"/><path d="M368 '+y+'H508" stroke="#4b8093" stroke-width="2.8"/><path d="M508 '+y+'H640" stroke="#194a64" stroke-width="2.8" stroke-dasharray="6 3"/>').join('')+'</g></svg></div>'
const pages=parts.map((t,i)=>{
 const [intro,...blocks]=t.trim().split(/\n\n+/)
 const [title,sub,name]=intro.split('\n')
 if(!name?.startsWith('@')||!title.startsWith('# ')||!sub.startsWith('~ '))throw Error(intro)
 return {num:String(i+1).padStart(2,'0'),label:name.slice(1),title:title.slice(2),sub:sub.slice(2),blocks}
})
function block(x){
 if(x.startsWith('$$')&&x.endsWith('$$'))return '<div class="eq">'+tex(x.slice(2,-2),true)+'</div>'
 if(x.startsWith('@')){const val=widgets[x.slice(1)];if(!val)throw Error(x);return val}
 if(x.startsWith('| ')){
  const tmp=x.split('\n').map(l=>l.split('|').slice(1,-1).map(c=>c.trim()))
  return table(tmp[0],tmp.slice(2),'numbers')
 }
 for(const [pat,tag] of [['## ','h2'],['! ','aside'],['> ','blockquote']]){
   if(x.startsWith(pat))return '<'+tag+(tag==='aside'?' class="note"':'')+'>'+inline(x.slice(pat.length))+'</'+tag+'>'
 }
 return '<p>'+inline(x)+'</p>'
}
require('./markdown.cjs')(pages,widgets,records)
const groups={1:'命题与代数',7:'整数计算',9:'中心的路径',16:'三段圆周估计',26:'结论与复核'}
const toc=pages.map((p,i)=>(groups[i+1]?'<h3>'+groups[i+1]+'</h3>':'')+'<a href="#s'+(i+1)+'"><span>'+p.num+'</span>'+p.label+'</a>').join('')
const html=pages.map((p,i)=>{
 try{
  const main=['<h1>'+inline(p.title)+'</h1>','<div class="sub">'+inline(p.sub)+'</div>',...p.blocks.map(block)].join('\n')
  return '<article class="sheet" id="s'+(i+1)+'"><header><a href="#s1"><i>q</i>组合数学 · 单峰性</a>'+src.control(i)+'<span class="no">'+p.num+'　'+p.label+'</span></header><main>'+main+'</main><footer><span><a href="https://github.com/2752792453s-star/q-narayana-unimodality">AI 生成 · 露米 / Codex · 2026-12-27</a></span><strong>修订稿　　'+p.num+' / '+pages.length+'</strong></footer></article>'
 }catch(e){throw Error('Page '+p.num+': '+e)}
}).join('\n')
const doc='<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>峰顶的四个 7 · q-m-Narayana 多项式的单峰性与最大系数的位置</title><!-- '+read('../THIRD_PARTY/KaTeX-Fonts.txt')+' --><!-- KaTeX\n'+read(path.join(dist,'../LICENSE'))+' --><style>'+css+'\n'+read('base.css')+'\n'+read('paper.css')+'\n'+read('source.css')+'</style></head><body><button class="tocbtn screen" aria-expanded="false" aria-controls="toc">目录</button><nav id="toc" class="screen" aria-label="文章目录"><div>峰顶的四个 7</div>'+toc+'</nav><div id="pages">'+html+'</div>'+src.panel+'<script>'+read('plot.js')+'\n'+read('viewer.js')+'\n'+read('source.js')+'</script></body></html>'
if(html.includes('**')||html.includes('undefined')||html.includes('class="katex-error"'))throw Error('Unresolved markup')
fs.writeFileSync(path.resolve(__dirname,'paper.html'),doc)
console.log('PAPER',parts.length,'pages,',doc.split('class="katex"').length-1,'formulas')

