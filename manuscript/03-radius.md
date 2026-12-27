# 把一次差分写成路径积分
~ 现在固定 $1765\le k\le\lfloor D/2\rfloor$。以下用 $\mathrm i$ 表示虚数单位
@取系数

把多项式代入 $q=e^{-w/N}$，其中 $N>0$ 不必是整数。取实起点 $s>0$，令

$$\begin{aligned}
H_N(w)&=e^{Dw/(2N)}P(e^{-w/N}),&
d_N^*&=\frac{D+1-2k}{2N},\\
B_N(w)&=2N\sinh\frac{w}{2N},&
K_{N,s}(w)&=B_N(w)\frac{H_N(w)}{H_N(s)}e^{-d_N^*(w-s)}.
\end{aligned}$$

实数 $H_N(s)>0$。这里 $d_N^*$ 分子中的 $+1$ 正来自 $(1-q)$。事实上

$$K_{N,s}(w)=\frac{N e^{d_N^*s}}{H_N(s)}\,e^{kw/N}(1-q)P(q).$$

**引理 2。** 对任何实数 $s'$ 和连接两个端点的分段光滑路径，有

$$\operatorname{Im}\int_s^{s'+\mathrm i\pi N}K_{N,s}(w)\,dw
=\frac{\pi N^2e^{d_N^*s}}{H_N(s)}\Delta_k . \tag{9}$$

展开最右侧多项式。次数 $j\ne k$ 的项只需积分 $e^{(k-j)w/N}$，其原函数 $Ne^{(k-j)w/N}/(k-j)$ 在两端都是实数。次数 $k$ 的常数项正好给出 (9)。向上走时取 $\operatorname{Re}K\,dt$，向右走时取 $+\operatorname{Im}K\,ds'$。这是换路径仍能取出同一系数的理由。

## 把阶乘配成两组

记 $A=a/m$、$B=b/m$，$d=d_m^*>0$，$H=H_m$。由第 8 页的因子分解，$\operatorname{Re}w>0$ 时

$$H(w)=\prod_{(x,y)}\frac{\sinh(yw/2)}{\sinh(xw/2)},\quad
\begin{cases}
x=j/m,\ y=1+x+A\mathbf1_{\{j\le b\}},&1\le j\le m,\\
x=j/m,\ y=A+x,&1\le j\le b.
\end{cases}\tag{10}$$

两组都按重数计。第一组来自 $F_mP$ 中的两段连续因子与 $F_m$ 相除，第二组是中心化的 $e^{ab w/(2m)}G_{a,b}(e^{-w/m})$。因 $\sum(y-x)=D/m$，所有额外指数恰好约掉。下文 $\sum_1$ 只对第一组求和，$\sum$ 默认计入两组。

> **选圆的原则**　设 $T(u)=(\log H(u))'$。让 $T(u)=d$，则 $H(u+\mathrm it)e^{-\mathrm i dt}$ 在 $t=0$ 的一阶相位消失。离中心越近，所需的 $u$ 可以越小，必须保留主项中随 $u$ 一起缩小的因子。

---

# 所需的半径一定存在
~ 一个正线性泛函负责小 $u$，同一导数的另一种写法负责大 $u$
@选择半径

定义 $\psi_w(z)=w^2/(1+zw^2)$ 和

$$\mathcal L(f)=\sum_{(x,y)}\sum_{h\ge1}
\int_{(x/(2\pi h))^2}^{(y/(2\pi h))^2} f(z)\,dz .$$

积分区间都在 $[0,0.23]$ 内。由 $\sinh \xi/\xi=\prod_{h\ge1}(1+\xi^2/(\pi h)^2)$ 逐项取对数，利用 $\partial_z\log(1+zw^2)=\psi_w(z)$，得 $H(w)/H(s)=\exp\mathcal L(\psi_w-\psi_s)$。这里 $s>0$，$\operatorname{Re}w>0$，且对每个 $z\in[0,0.23]$ 均有 $\operatorname{Re}(1+zw^2)>0$，尤其可用在 $|\operatorname{Im}w|\le1.6$。区间总长度有限，连续被积函数有界，故可绝对求和。

用 $\sum h^{-2}=\pi^2/6$、$\sum h^{-4}=\pi^4/90$ 可得每对对 $\mathcal L(1),\mathcal L(z)$ 的贡献分别为 $(y^2-x^2)/24$ 和 $(y^4-x^4)/2880$。因 $x^2+y^2\le10$，

$$\begin{aligned}
\mathcal L(1)&=v/2,\quad \mathcal L(z)\le v/24,\\
v&=\frac{\sum(y^2-x^2)}{12}
=\frac m6(1+AB(1+A+B))+\frac{1+2AB}{12}.
\end{aligned}$$

因此 $18\le m/6\le v$，$v/2\le m(0.085+AB/4)\le0.335m$。实轴 $0\le u\le R$ 上 $|\partial_u\psi_u|\le2R$，可逐项求导，$T$ 连续延拓到 $T(0)=0$，且由 $(1+x)^{-2}\ge1-2x$，

$$vu(1-u^2/6)\le T(u)=\mathcal L\left(\frac{2u}{(1+zu^2)^2}\right)\le vu. \tag{11}$$

**中心。** 若 $d<T(0.86)$，介值定理给出 $0<u<0.86$ 使 $T(u)=d$。由 $2md\ge1$ 得 $1/u\le1.34m^2$，另有 $\sqrt v\le0.079m$。

**其余位置。** 若 $d\ge T(0.86)$，设 $M=m/u$，$X=ux,\ Y=uy$，$[f]=\sum(f(X)-f(Y))$。对 (10) 求导得 $uT(u)=-[\kappa]$，$\kappa(x)=(x/2)\coth(x/2)$。因 $0\le\kappa(x)-x/2=x/(e^x-1)\le e^{-x/2}$，且每组 $\sum_j e^{-j/(2M)}\le2M$，

$$u(T(u)-d)\ge (k-1/2)/M-4M.$$

左端在 $u=0.86$ 时非正，而在 $u=m/21$ 时至少为 $1/42$。故有解 $0.86\le u\le m/21$，从而 $M\ge21$。这里无须证明解唯一。

---

# 中心的四段路径
~ $0<u<0.86$。所有积分都乘以 $\sqrt v/u$ 后比较
@中心 · 相位

在 (9) 中取 $N=m$、$s=u$，简写 $K=K_{m,u}$。先沿实部 $u$ 上升到虚部 $\pi$，再把实部移至 1，最后升到 $\pi m$。此处的 $X,Y$ 临时表示对数的实部与相位。

@path

在 $w=u+\mathrm it$ 上写 $K=B_m(w)e^{X+\mathrm iY}$，相位中已并入 $-dt$。置 $p=zu^2,\ h=zt^2$，$J=(1+p-h)^2+4ph$，则由 $T(u)=d$ 通分得

$$\begin{aligned}
X&=-t^2\mathcal L(r),& r&=\frac{1-3p-h}{(1+p)J},\\
Y&=2ut^3\mathcal L(z\,l),& l&=\frac{2-2p-h}{J(1+p)^2}.
\end{aligned}$$

本页处理 $t\le1.3$ 和 $u\le0.2,\ t\le1.6$ 两种情形。均有 $p\le0.171$、$h\le0.59$，且 $h\le0.39$ 或 $p\le0.01$。断言

$$1-6p\le r\le1/(1-h),\qquad 0\le l\le2/(1-h)^2.$$

上界来自 $J\ge(1-h)^2$。分子都非负。只需在 $6p<1$ 时证明第一条下界。清分母后左边与右边的目标差为

$$15p^2+17p^3+6p^4+(1-12p-2p^2+12p^3)h-(1-5p-6p^2)h^2.$$

若 $h\le0.39$，用 $h^2\le0.39h$，含 $h$ 的部分至少为 $(0.61-10.05p)h$。若系数为负，代 $h=0.39$，再用 $p^3\ge0.03p-0.002$ 和 $15(p-0.114)^2\ge0$ 即可。若 $p\le0.01$，用 $h^2\le0.59h$，对应系数至少为 $0.41-9.05p\ge0$。

应用两条矩界，得到

$$\begin{aligned}
-\frac{vt^2}{2(1-0.23t^2)}\le X&\le-\frac{vt^2}2(1-u^2/2)\le-0.315vt^2,\\
0\le Y&\le\frac{uvt^3}{6(1-0.23t^2)^2}.
\end{aligned}\tag{12}$$

---

# 先守住一段正贡献
~ 主段下界为 $0.18$。相位误差要保留一个 $u$，才能一直算到峰顶
@中心 · 主段

**第一段，$0\le t\le1.3$。** 展开双曲正弦，利用 $m\ge108$，在 $t\le1.6$ 有 $0.99u\le\operatorname{Re}B_m\le1.01u$，$|\operatorname{Im}B_m|\le1.01t$。在 $t\le1$，由 (12) 得 $Y\le0.29uvt^3\le0.25vt^3$。对 $\cos Y$ 用 $1-Y^2/2$，对 $|\sin Y|$ 用 $Y$，线性误差保留带 $u$ 的界，得到

$$\frac{\operatorname{Re}K}u\ge0.99e^X-e^{-0.315vt^2}
\left(0.51\cdot0.25^2v^2t^6+0.30vt^4\right).$$

在 $0\le t\le1/\sqrt v$，有 $X\ge-0.51$，故首项至少为 $0.59$。记 $I_j=\int_0^1t^je^{-0.315vt^2}dt$。将 $I_0$ 的上限延至无穷得 $I_0\le1.58/\sqrt v$。分部积分给出 $0.63vI_{j+2}\le(j+1)I_j$。因此归一化误差至多为

$$\frac{1.58}{v}\left(\frac{0.51\cdot0.25^2\cdot15}{0.63^3}
+\frac{0.30\cdot3}{0.63^2}\right)\le\frac{6.61}v.$$

故 $[0,1]$ 至少贡献 $0.59-6.61/18\ge0.22$。在 $[1,1.3]$，由 $Y\le0.45uvt^3$ 得 $|\operatorname{Re}K|/u\le(1.01+1.31v)e^{-0.315vt^2}$。右边乘 $t\ge1$ 后积分，利用 $\sqrt v e^{-0.315v}\le4.25\cdot0.00345$，损失至多 $0.034$，故第一段贡献至少为 $0.18$。

## 把余下三段归结为同一个求和

设 $w=s+\mathrm it$，$u\le s\le1$，定义

$$Q_{s,t}(x)=\frac{|\sin(tx/2)|}{\sinh(sx/2)},\quad
\ell_{s,t}(x)=\tfrac12\log(1+Q_{s,t}(x)^2),\quad
L_{s,t}=\sum_1(\ell_{s,t}(x)-\ell_{s,t}(y)).$$

第二组是中心化的 $G_{a,b}$，由非负系数，圆上模长不超过同半径的正实值。第一组用 $|\sinh(\alpha+\mathrm i\beta)|^2=\sinh^2\alpha+\sin^2\beta$。沿实轴移动时

$$\psi_s-\psi_u-(s-u)\frac{2u}{(1+zu^2)^2}
=\frac{(s-u)^2(1-zu(u+2s))}{(1+zu^2)^2(1+zs^2)}\le(s-u)^2.$$

故由 $T(u)=d$，对实轴差应用 $\mathcal L$ 即得

$$|K(w)|\le |B_m(w)|\exp\!\left(-L_{s,t}+v(s-u)^2/2\right). \tag{13}$$

