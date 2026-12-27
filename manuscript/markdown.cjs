// Publish a single readable Markdown file with the tables expanded.
const fs=require('fs'),path=require('path')
module.exports=(pages,widgets,records)=>{
 const ticks=String.fromCharCode(96).repeat(3)
 const clean=s=>s.replace(/<a href="#s\d+">([^<]*)<\/a>/g,'$1').replace(/\|/g,'\\|')
 const row=items=>'| '+items.map(clean).join(' | ')+' |'
 const refs=[...widgets.refs.matchAll(/<li id="ref(\d+)">(.+?)\. <em>(.+?)<\/em>\. <a href="([^"]+)">([^<]+)<\/a><span class="rel">([^<]+)<\/span><\/li>/g)]
 if(refs.length!==3)throw Error('References missing')
 const aux={
   plot:'初始参数为 $(m,a,b)=(3,1,1)$，自常数项起，完整系数列如下。\n\n$$\n1,\\ 2,\\ 3,\\ 5,\\ \\mathbf 7,\\ \\mathbf 7,\\ \\mathbf 7,\\ \\mathbf 7,\\ 5,\\ 3,\\ 2,\\ 1.\n$$',
   path:'四段路径按下列顺序走。这里横轴是虚部，纵轴是实部。\n\n$$\nu\\longrightarrow u+1.3\\mathrm i\\longrightarrow u+\\pi\\mathrm i\\longrightarrow 1+\\pi\\mathrm i\\longrightarrow 1+\\pi m\\mathrm i.\n$$',
   arcmap:'中翼分点依次是 $0,0.38,\\pi/u,\\pi,\\pi M$。深翼分点依次是 $0,0.38,0.7,\\pi,\\pi M$。',
   python:ticks+'sh\n'+widgets.python.replace(/<\/?pre>/g,'')+'\n'+ticks,
   refs:refs.map(([,i,a,b,h,t,z])=>i+'. '+a+'. *'+b+'*. ['+t+']('+h+')。'+z).join('\n')
 }
 const render=x=>{
   if(x[0]==='@'){
      const k=x.slice(1)
      if(aux[k])return aux[k]
      const [head,body]=records.get(widgets[k])
      return [row(head),row(head.map(()=> '---')),...body.map(row)].join('\n')
   }
   if(x.startsWith('$$')&&x.endsWith('$$'))return '$$\n'+x.slice(2,-2).trim()+'\n$$'
   if(x.startsWith('## '))return '#'+x
   if(x.startsWith('! '))return '> '+x.slice(2)
   return x.replaceAll("下图中","下列例子中").replaceAll("图中的","开篇的")
 }
 const out=pages.map((p,i)=>{
   const title=i===0?'# '+p.title:'## '+p.num+'　'+p.title
   const sub=i===0?p.sub+'\n\nAI 生成 · 露米 / OpenAI Codex · 2026 年 12 月 27 日 · [GitHub 仓库](https://github.com/2752792453s-star/q-narayana-unimodality)\n\n本文件按 PDF 的 28 页编号分节，表格全部展开，图示以系数列或路径端点代替。':p.sub
   return [title,sub,...p.blocks.map(render)].join('\n\n')
 }).join('\n\n---\n\n')+'\n'
 if((out.match(/^## \d\d　/gm)||[]).length!==27 || /(^@|undefined|<a href)/m.test(out))throw Error('Markdown export incomplete')
 fs.writeFileSync(path.join(__dirname,'paper.md'),out)
}
