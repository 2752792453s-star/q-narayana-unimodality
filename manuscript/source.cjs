const fs=require('fs'),path=require('path'),crypto=require('crypto')
const references=require('./references.json')
const project=path.resolve(__dirname,'..')
const manifest=JSON.parse(fs.readFileSync(path.join(project,'evidence','success.json'),'utf8'))
const sources={}
for(const [name,digest] of Object.entries(manifest.sources_sha256)){
 if(!/^Narayana(?:\/[A-Za-z0-9_]+)*\.lean$/.test(name))throw Error('Unexpected source path')
 const bytes=fs.readFileSync(path.resolve(project,name))
 if(crypto.createHash('sha256').update(bytes).digest('hex')!==digest)throw Error('Lean checksum: '+name)
 sources[name]=bytes.toString('utf8')
}
if(Object.keys(sources).length!==234 || references.length!==28)throw Error("Unexpected source map")
for(const [label,id,name,line] of references.flat()){
 const s=sources[name].split('\n')[line-1]
 if(!s.includes(id.split('.').at(-1))||!/(theorem|def|lemma|abbrev|structure|class)\s+/.test(s)) throw Error("Reference: "+id)
}
const payload=JSON.stringify({references,sources}).replaceAll('<','\\u003c')
const control=i=>'<button type="button" class="linkLean screen" data-for="'+i+'" aria-haspopup="dialog" aria-controls="lean-dialog">对照 Lean</button>'
const panel='<dialog id="lean-dialog" aria-labelledby="ld-title"><div class="ld-wrap"><div class="ld-top"><div><div id="ld-title"></div><div id="ld-intro">按证明内容选定理，或在全部 234 个文件中查找。不同证明写法见第 28 页。</div></div><button type="button" class="ld-close" aria-label="关闭源码">关闭</button></div><div id="ld-nav" aria-label="本页相关声明"></div><div class="ld-find"><input type="search" id="ld-search" placeholder="查找文件或声明" aria-label="查找 Lean 文件或声明"><select aria-label="搜索结果" id="ld-files"></select></div><div id="ld-id"></div><pre id="ld-code" tabindex="0"></pre><div class="ld-foot"><span id="ld-path"></span><button type="button" id="ld-save">保存源码</button></div></div></dialog><script type="application/json" id="lean-src">'+payload+'</script>'
module.exports={control,panel}
