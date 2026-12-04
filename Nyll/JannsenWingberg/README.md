# 有限 $p$ 進体の絶対ガロア群の表示

奇素数 $p$ と有限拡大 $K/\mathbf Q_p$ に対し、$G_K=\operatorname{Gal}(K^{\mathrm{sep}}/K)$ の位相的生成元を

$$
\sigma,\ \tau,\ x_0,\ldots,x_n
$$

と取る。ここで $n=[K:\mathbf Q_p]$、$f=[k_K:\mathbf F_p]$、$q=p^f$ である。$\sigma$ は算術 Frobenius の持ち上げ、$\tau$ は tame inertia の生成元の持ち上げで、$x_0,\ldots,x_n$ が生成する閉正規部分群は pro-$p$ である。$s$ は wild inertia が $\mu_{p^s}$ に自明に作用する最大の整数である。Lean の入口は `exists_padicFiniteExtension_absoluteGaloisPresentation` で、表示のパラメータをすべて存在量化する。[算術的な表示](Arithmetic/AbsoluteGaloisPresentation.lean) · [円分指標からのパラメータの構成](Arithmetic/AbsoluteGaloisPresentationParameters.lean)

## 二つの定義関係

$$
\begin{aligned}
\sigma\tau\sigma^{-1} &= \tau^q,\\
\sigma x_0\sigma^{-1}
  &= N_1(x_0;\tau)^{\iota_p(g)}\,x_1^{p^s}\,C_n .
\end{aligned}
$$

$\iota_p:\mathbf Z_p\to\widehat{\mathbf Z}$ は $p$ 成分への埋め込みである。$\chi$ を $\mu_{p^s}$ 上の作用が定める tame 商の指標、$\bar\rho$ を $\rho$ の tame 商での像とする。$g\in\mathbf Z_p^\times$ は $\chi(\bar\sigma)$ の持ち上げ、$\beta(t)$ は $\chi(t)^{-1}$ の持ち上げで、いずれも $\bmod\,p^s$ での持ち上げである。さらに $\beta(\bar\sigma)=g^{-1}$ とし、全ての $j\in\mathbf Z$ に対して $\beta(\bar\tau^j)=[\chi(\bar\tau)\bmod p]^{-j}$ と取る。角括弧は Teichmüller 持ち上げを表す。[指定したパラメータでの実現定理](Arithmetic/FiniteRealization.lean)

正規化した語を

$$
N_k(x;\rho)=
\left(\prod_{j=0}^{p-2}
       x^{\iota_p(\beta(\bar\rho^{\,j}))}\rho^k\right)^{
       \iota_p((p-1)^{-1})}
$$

と書く。積は添字の昇順に取る。交換子は $[u,v]=uvu^{-1}v^{-1}$ とし、$n$ の偶奇により

$$
C_{2m}=\prod_{j=0}^{m-1}[x_{2j+1},x_{2j+2}],
\qquad
C_{2m+1}=[x_1,Y]\prod_{j=0}^{m-1}[x_{2j+2},x_{2j+3}]
$$

である。[関係語の Lean 定義](Presentation/FiniteExtensionModel.lean)

奇数次で現れる $Y$ は次の語である。$e_2\in\widehat{\mathbf Z}$ を $2$ 成分が $1$、他が $0$ の元とし、$\sigma_2=\sigma^{e_2}$、$\tau_2=\tau^{e_2}$ と置く。$a,b\in\mathbf Z$ は、逆円分指標を $\bmod\,p$ に落とした $\eta$ に対し、$-\eta(\bar\sigma\bar\tau^a)$ が平方、$-\eta(\bar\sigma\bar\tau^b)$ が非平方となるように取る。

$$
\begin{gathered}
\rho=\tau_2^{p+1},\quad u=\sigma_2\tau_2^a,\quad
v=\sigma_2\tau_2^b,\quad z=\tau_2^{(p+1)/2},\\
A=N_2(x_1;\rho),\qquad B=N_2(A;u),\\
Y=(\rho x_1\rho^{-1})(uAu^{-1})(vBv^{-1})(zBz^{-1}).
\end{gathered}
$$

## 表示の意味

$F$ をこれら $n+3$ 個の記号上の自由副有限群、$W$ を $x_0,\ldots,x_n$ の $F$ における閉正規閉包とする。$O^p(W)$ は $W$ の有限 $p$ 群への連続準同型の核の共通部分である。上の二式をそれぞれ「語 $r_t$、$r_w$ が $1$」という形に書くと、連続同型

$$
G_K \simeq F\big/\overline{\langle\!\langle r_t,\ r_w,\ O^p(W)\rangle\!\rangle}
$$

が得られる。tame 関係と wild 部分の pro-$p$ 条件を先に課すと、残る核は $r_w$ 一つの閉正規閉包である（`relative_quotient_equiv`）。したがって二式を満たす生成元の割り当ては、その wild 生成元の閉正規閉包が pro-$p$ となる副有限群への連続準同型に一意に延びる。[相対副有限群表示の核](Profinite/ProPResidual.lean) · [表示の普遍性](Presentation/FiniteExtensionModelUniversalProperty.lean)

ここで用いる分裂する有限 tame 商には、mathlib の半直積による表示がある。慣性の位数を $e$、Frobenius の位数を $d$ とすると、各元は $0\le i<e$, $0\le j<d$ に対して一意に $\tau^i\sigma^j$ と書け、群の位数は $ed$ である。[半直積による有限群の表示](Tame/FiniteTameGroup.lean) · [有限 tame 商との同型](Tame/StageCoordinates.lean)
