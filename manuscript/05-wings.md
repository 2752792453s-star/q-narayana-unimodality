# 从中心向左，沿圆取系数
~ $0.86\le u\le m/21$，$M=m/u\ge21$。半径是 $e^{-1/M}$
@圆周 · 变量

沿用 (10) 的两组数对，置 $X=ux,\ Y=uy$。因此 $X=j/M$，第一组 $Y\ge u+X$。恢复第 10 页的记法 $[f]=\sum(f(X)-f(Y))$。在 (9) 中取 $N=M$、$s=s'=1$，有 $H_M(w)=H_m(uw)$，$d_M^*=ud=-[\kappa]$。再除以正数 $B_M(1)$，写

$$\mathcal A(t)=\frac{\sinh((1+\mathrm it)/(2M))}{\sinh(1/(2M))},\qquad
G(t)=\frac{K_{M,1}(1+\mathrm it)}{B_M(1)}
=\mathcal A(t)e^{-L(t)+\mathrm i\Phi(t)} .\tag{15}$$

定义 $\ell_t(x)=\ell_{1,t}(x)$，$\alpha_t(x)=\operatorname{Im}\big(x(1+\mathrm it)/2+\log(1-e^{-x(1+\mathrm it)})\big)$。对数的自变量实部为正，故 $\alpha_t$ 是从 0 出发的连续辐角。于是

$$L(t)=[\ell_t],\qquad\Phi(t)=-[\alpha_t]-udt,\qquad
|\mathcal A(t)|\le\sqrt{1+t^2}.$$

由第二组高斯因子的非负性，任意 $t$ 下都有 $L(t)\ge\sum_1(\ell_t(X)-\ell_t(Y))$。这是对整组的判断，长弧上不能逐对断言差非负。

## 相位里的一阶项恰好消失

记 $\operatorname{sinc}z=\sin(z)/z$，在 0 处取 1。令

$$\begin{aligned}
f_2(x)&=\left(\frac{x/2}{\sinh(x/2)}\right)^2,&f_3(x)&=\kappa(x)f_2(x),&E(x)&=1-f_2(x),\\
C_t(x)&=t^2\operatorname{sinc}^2(xt/2),&h_x&=f_2(x)C_t(x),&b_x&=\frac{f_3(x)C_t(x)}{1+h_x}.
\end{aligned}$$

直接求模并对辐角求导，得到 $2\ell_t(x)=\log(1+h_x)$ 和 $\partial_t\alpha_t(x)=\kappa(x)-b_x$。因此 $\Phi'(t)=[x\mapsto b_x]$。

下面反复用到 $f_2$ 递减、$0<f_2\le f_3\le1$ 和

$$\frac{x^2}{12+x^2}\le E(x)\le\frac{x^2}{12} .\tag{16}$$

为验证这些界，置 $z=x/2$、$s=\sinh z$、$c=\cosh z$。由 $zc\ge s$ 得单调性。$s^2\ge z^2+z^4/3$ 给出左界，并使 $(s^3-z^3c)'\ge z^3(zc-s)\ge0$，故 $f_3\le1$。右界令 $g=z^2-(1-z^2/3)s^2$，则 $\tfrac32g''=(zc-s)(zc+5s)+z^2s^2\ge0$，而 $g(0)=g'(0)=0$。

---

# 三个区间共用的积分估计
~ 按鞍点参数 $u$ 分为近翼、中翼、深翼。区间端点允许重合
@圆周 · 通用估计

给定正数 $W$，把积分记作 $J_W(l,r)=\sqrt W\int_l^r\operatorname{Re}G(t)\,dt$。各情形将分别证明

$$|\Phi(t)|\le Wt^3/3\quad(t\ge0),\qquad
2L(t)\le Wt^2/(1-t^2)\quad(0\le t<1). \tag{17}$$

**主段。** 当 $0\le t\le1$，由 $M\ge21$ 得 $0.999\le\operatorname{Re}\mathcal A\le1$，$|\operatorname{Im}\mathcal A|\le1.01t$。令 $x=t\sqrt W$，$0<w\le W$，用正弦和余弦的初等界得

$$\operatorname{Re}G(t)\ge e^{-L(t)}B_w(x),\qquad
B_w(x)=0.999-\frac{x^6/18+1.01x^4/3}{w} .$$

记 $P_7(y)=\sum_{j=0}^7(-y)^j/j!\le e^{-y}$ 对 $y\ge0$ 成立。按下表取参数。$0\le x\le r$ 时，$L\le\gamma x^2$，$0\le B_w\le1$。用 $ab\ge a+b-1$（$a,b\in[0,1]$），再逐项积分。

$$J_W(0,r/\sqrt W)\ge\int_0^r\big(P_7(\gamma x^2)+B_w(x)-1\big)\,dx\ge g_0.$$

@core

每行 $B_w(c)\ge0$，$r\le c\le t_0\sqrt W$，故可无损延至 $c/\sqrt W$。若在 $[0,t_0]$ 上另证 $2L\ge\beta Wt^2$，剩余部分乘 $t\sqrt W/c\ge1$ 后积分，得

$$J_W(0,t_0)\ge g_0-\frac{\sqrt{1+t_0^2}}{\beta c}e^{-\beta c^2/2}\ge g .\tag{18}$$

**分段损失。** 在目标弧与 $[p,v]$ 的交集上，若 $L\ge\eta R$、$R\ge R_0>0$、$\sqrt W\le KR$、$\eta R_0\ge1$，则由 $R e^{-\eta R}$ 递减和 (15)，损失至多为

$$E_0=(v-p)K C R_0\sigma,\qquad C\ge\sqrt{1+v^2},\quad \sigma\ge e^{-\eta R_0}. \tag{19}$$

后文的 $E$ 列是 $E_0$ 的上界。区间超出实际弧段的部分无需积分。对 $t$ 的分段要逐段相加，对 $u$ 的分区只取适用的一组。

---

# 近翼，先找到合适的宽度
~ $0.86\le u\le2$。若只按因子个数估计，就会丢掉分子分母之间的抵消
@近翼 · 主段

取 $W=\sum E(Y)$、$S=W-\sum E(X)=[f_2]$。长度为 $n=m,b$ 的两组分别有 $X=j/M$、$Y\ge(n+j)/M$。比照量 $(n+j)/M\le2u$，实际 $Y$ 可以更大。令 $U(n)=\sum_{j=1}^n j^2$、$V(n)=U(n)+2n^3+n^2$。由 (16)，

$$W\ge\frac{V(m)+V(b)}{(12+4u^2)M^2}\ge\frac{7mu^2}{3(12+4u^2)},\qquad
W-S\le\frac{U(m)+U(b)}{12M^2}.$$

平方和公式给出 $U(m)+U(b)\le0.15(V(m)+V(b))$，故 $S/W\ge0.85-0.05u^2$。合并两式，清分母后只需对关于 $u^2$ 的凹二次式验两端。所得 $W$ 下界即上页的 $w$，另有

@close

**验证 (17)。** 对 $t\ge0$，由 $C_t(x)\ge t^2(1-x^2t^2/12)$、$x^2 f_2(x)/12\le E(x)$ 和 $f_2\le f_3$ 有

$$t^2-(1+t^2)t^2E(x)\le h_x\le t^2,\qquad
0\le\frac{t^2}{1+t^2}-b_x\le t^2E(x).$$

后一式右界用 $b_x\ge h_x/(1+t^2)$。左界用 $f_3\le1$、$f_2\ge1-x^2/12$ 和 $\operatorname{sinc}^2 z\,(1+z^2/3)\le1$。最后一式在 $z\ge\pi/2$ 时直接成立，较小时令 $g=z^2-(1+z^2/3)\sin^2z$，有 $\tfrac32g''=(\sin z-z\cos z)(5\sin z+z\cos z)+z^2\sin^2z\ge0$。

同一对的两个偏差都在 $[0,t^2E(Y)]$ 内。相减、求和后从 0 积分即得相位界。又由 $\log v\le v-1$，当 $t<1$ 有 $0\le\log(1+t^2)-2\ell_t(x)\le t^2E(x)/(1-t^2)$，逐对相减即得 (17)。

**验证 (18) 的前提。** 若 $0<X\le Y$、$0\le Xt\le\pi$，则 $C_t(Y)\le C_t(X)$。在 $Yt/2\le\pi$ 用正弦商递减，越过 $\pi$ 后用 $1/\pi\le\operatorname{sinc}(Xt/2)/2$。由对数差的下界得

$$2(\ell_t(X)-\ell_t(Y))\ge (f_2(X)-f_2(Y))\frac{C_t(X)}{1+C_t(X)}. \tag{20}$$

令 $u\le c_1$，$t\le0.6$。右端分式至少为 $t^2(1-c_1^2 t^2/12)/(1+t^2)$。两行都满足 $1.36\beta\le\rho(1-0.36c_1^2/12)$，故 $2L\ge\beta Wt^2$。由 (18)，$J_W(0,0.6)\ge0.56$。

