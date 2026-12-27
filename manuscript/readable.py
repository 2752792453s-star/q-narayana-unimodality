"""Create a portable single Markdown document for reviewers without ZIP access."""
from pathlib import Path
import re,hashlib,json
v=Path(__file__).resolve().parent
root=v.parent
lean=root
checks=root/'reproduction'
logs=checks/'logs'
proof=v/'paper.md'
sig=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:p.read_text(encoding='utf-8').replace('\r\n','\n').rstrip()

def fenced(path,lang):
    data=read(path)
    assert '~~~' not in data
    return '~~~'+lang+'\n'+data+'\n~~~\n'

def github_math(text):
    """Protect TeX from Markdown parsing in the review copy, before appending source code."""
    # The GitHub renderer filters \operatorname and can read i<N as markup.
    text = re.sub(r"\\operatorname\{(Re|Im|sinc)\}",
                  r"\\mathop{\\mathrm{\1}}\\nolimits ", text)
    text = text.replace("i<N", "i < N")

    def equation(match):
        display, inline = match.groups()
        if display is not None:
            return "```math\n" + display + "\n```"
        # GitHub expects a word boundary even after some CJK punctuation.
        gap = " " if match.start() and not text[match.start()-1].isspace() else ""
        return gap + "$`" + inline + "`$"

    return re.sub(r"^\$\$\n([\s\S]*?)\n\$\$$|\$([^$`\n]+)\$", equation, text, flags=re.M)


def build():
    body=read(proof)
    assert body.count('## ' )>=27
    assert re.findall(r'\\tag\{(\d+)\}',body)==[str(k) for k in range(1,25)]
    assert all(x not in body for x in ['@near','@plot','@python','@refs','@map','下图中','图中的'])
    note="""> 本文件可直接审读，无需打开压缩包。第 1 至 28 节对应同号 PDF 页。正文后有 Lean 根文件、公理审计摘要、三份完整的 Python 复算脚本及结果。完整 Lean 工程见项目仓库。审读时请区分论文论证、形式化命题和附加复算的范围。"""
    body=body.replace('# 峰顶的四个 7\n','# 峰顶的四个 7\n\n'+note+'\n',1)
    body+="""

---

## 附录 A　Lean 形式化声明与依赖检查

下面列出根文件原文。请先核对 `in_full` 从三个自然数出发所断言的命题。原题参数 `k` 对应正文的 $k_0$，内部参数是 $m,k,n-m-k$。Lean 用整系数多项式的交叉乘积等式表达商的存在唯一性。根文件依赖配套工程中的模块，单独复制一个文件不能重建这些证明。

"""
    body=github_math(body)
    target=lean/'Narayana.lean'
    record=json.loads(read(lean/'evidence/success.json'))
    assert record['sources_sha256']['Narayana.lean']==sig(target.read_bytes())
    body+=fenced(target,'lean')
    lines=read(lean/'evidence/Audit.log').splitlines()
    summary=[line for line in lines if line.startswith(('AUDIT_ROOT ','AUDIT_OK '))]
    trace=read(lean/'evidence/Trace.log').splitlines()[-1]
    assert len(summary)==9 and trace.startswith("TRACE_OK 7873")
    body+="""
下列记录来自完整重编后的公理审计和对 `in_full` 的依赖追踪。审计统计项目各模块的定理记录，包含重复条目。追踪只统计根定理实际使用的不同项目声明。两种口径不同。另列的 `earlier_check` 是从主定理推出的旧检查结果，并未参与 `in_full` 的证明。

~~~text
"""+'\n'.join(summary+[trace])+"""
~~~

## 附录 B　独立复算脚本

三段脚本各自只依赖 Python 3.10 或更高版本的标准库。把每个代码块单独保存为其标题所示的文件。第一段加 `--full` 才会重算全部有限差分。后两段从正文的分析引理出发，对常数、端点和区间覆盖做有理数运算。各程序的运行结果不充当 Lean 定理的前提。读者仍需检查解析推导是否适用于所有允许的参数。

"""
    for name,cmd,why in [('audit_integer',' --full --jobs 4','高斯矩形、低次项、覆盖计数和全部有限差分'),
                        ('audit_center','','中心参数及四段路径'),
                        ('audit_wings','','近翼、中翼、深翼与共用圆弧')]:
        script=checks/(name+'.py')
        log=logs/(name+'.log')
        out=read(log)
        body+='### '+name+'.py　'+why+'\n\n运行命令为 `python '+name+'.py'+cmd+'`。\n\n'+fenced(script,'python')
        if name=='audit_integer':
            assert 'FULL_OK: counts [7687, 289500, 1206078026]' in out
            assert len(re.findall(r'^m=',out,re.M))==107
            out='\n'.join(out.splitlines()[:4]+out.splitlines()[-1:])
            body+='\n结果摘要，完整的 107 行运行记录见仓库 `reproduction/logs/`。\n\n'
        else:
            body+='\n运行结果如下。\n\n'
        body+='~~~text\n'+out+'\n~~~\n\n'
    body+='## 附录 C　原文件校验值\n\n下列 SHA-256 校验值针对仓库中的文件字节，包括末尾换行。复制 Markdown 代码时，编辑器可能改变换行符。\n\n~~~text\n'
    for p in [target]+[checks/('audit_'+n+'.py') for n in ['integer','center','wings']]:
        body+=sig(p.read_bytes())+'  '+p.name+'\n'
    body+='~~~\n'
    if re.search(r'[A-Z]:[\\/]|file:///|\\Users\\|\\AppData\\',body):
        raise RuntimeError('A local path appeared in the text')
    t=v/'review-copy.md'
    t.write_text(body,encoding='utf8',newline='\n')
    extracted=re.findall(r'~~~python\n(.*?)\n~~~',body,re.S)
    assert len(extracted)==3
    for snippet,stem in zip(extracted,['integer','center','wings']):
        assert snippet==read(checks/('audit_'+stem+'.py'))
        compile(snippet,'audit_'+stem+'.py','exec')
    print('REVIEW_COPY_OK',len(body.encode('utf8')),'bytes;',len(extracted),'full code listings;',sig(t.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    build()
