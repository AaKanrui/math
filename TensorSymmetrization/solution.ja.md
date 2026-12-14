# テンソルの対称化でトレースはどう変わるか

[English](solution.en.md) · [Lean](Proof.lean)

## 元の問題

Kris の [MathOverflow #492380](https://mathoverflow.net/questions/492380/trace-inequality-for-symmetrized-tensor-products) では、$(\mathbb C^k)^{\otimes N}$ に作用する自己共役な単純テンソル $a,b$ を考える。因子の順序を入れ替えるユニタリ作用素を $U_\pi$ とし、

```math
S_N(x)=\frac1{N!}\sum_{\pi\in\mathfrak S_N}U_\pi x U_\pi^*
```

とおく。このとき $\operatorname{tr}(e^{S_N(a)}e^{S_N(b)})\le \operatorname{tr}(e^a e^b)$ は常に成り立つか。トレースは対称部分空間に制限せず、**テンソル積空間全体**でとる。

## 定理

**成り立たない。** $k=N=2$ で左辺が $586$、右辺が $514$ になる例がある。さらに、一様平均の代わりに、置換の任意の確率分布 $w$ による平均 $T(x)=\sum_\pi w_\pi U_\pi x U_\pi^*$ を考える。少なくとも二つの置換に正の確率があれば、$k,N\ge 2$ を固定しても、比

```math
\frac{\operatorname{tr}(e^{T(a)} e^{T(b)})}{\operatorname{tr}(e^a e^b)}
```

の下限は $0$ で、上限は無限大である。しかも、$a,b$ は**互いに可換な正定値の単純テンソル**に限ってよい。トレースの巡回性を使えば分子も分母も正定値行列のトレースに書き直せるため、比そのものは常に正である。置換が一通りしかなければ、ユニタリ不変性から比は $1$ になる。

## 発想：最大固有値の先を見る

二つの行列をそれぞれ $t$ 倍してから指数関数をとると、大きな固有値ほど強く効く。ただし、最大固有値どうしの組がトレースに寄与するには、対応する固有ベクトルに重なりが要る。そこで、最初は二つの最大固有ベクトルが直交していて、平均すると初めて重なりが生じるように選んでみる。最大固有値そのものは下がっても、この効果が勝つことがある。

## 証明 1：四次元の反例

$P=\operatorname{diag}(1,0)$、$Q=I-P$ とし、$J$ を全成分が $1$ の $2\times 2$ 行列とする。

```math
A=2P\otimes J,\quad B=2Q\otimes J,\quad
a=(\log 4)A,\quad b=(\log 4)B
```

とおく。対称化すると $X=S_2(A)=P\otimes J+J\otimes P$、$Y=S_2(B)=Q\otimes J+J\otimes Q$ となる。座標を辞書順に並べ、次の列ベクトルを使う。

```math
\begin{aligned}
p&=(1,1,0,0)^T,& q&=(0,0,1,1)^T,\\
r&=(2,1,1,0)^T,& s&=(0,1,1,2)^T,& h&=(0,1,-1,0)^T.
\end{aligned}
```

各成分を比べると、

```math
A=2pp^T,\quad B=2qq^T,\quad
2X=rr^T+hh^T,\quad 2Y=ss^T+hh^T
```

を得る。$p,q,r,s,h$ の長さの二乗は順に $2,2,6,6,2$。また $p^Tq=0$、$r^Th=s^Th=0$ だが、$r^Ts=2$ である。対称化によって最大固有値はともに $4$ から $3$ に下がる一方、対応する単位固有ベクトルの内積の二乗は $0$ から $1/9$ に増える。

直交固有基底のうち、固有値 $\lambda$ に属するベクトル $v$ が $4^M-I$ に寄与する項は $(4^\lambda-1)vv^T/(v^Tv)$ である。したがって、

```math
\begin{aligned}
2\cdot4^A &= 2I+255pp^T,&
2\cdot4^B &= 2I+255qq^T,\\
2\cdot4^X &= 2I+21rr^T+3hh^T,&
2\cdot4^Y &= 2I+21ss^T+3hh^T.
\end{aligned}
```

あとは $\operatorname{tr}(vv^Tww^T)=(v^Tw)^2$ を使えばよい。

```math
\begin{aligned}
\operatorname{tr}(4^A4^B)&=4+2\cdot255=514,\\
\operatorname{tr}(4^X4^Y)&=4+2(63+3)+63^2/9+3^2=586.
\end{aligned}
```

## 証明 2：次元も因子の数も変えず、比をいくらでも大きくする

正の確率をもつ異なる二つの置換は、どこか一つの因子を異なる位置へ移す。その因子を第 $1$ 因子と呼び、移動先が第 $j$ 番目になる確率を $p_j$ とする。

$R$ は実対称正定値で、全成分が正、各行の和が $1$ の行列とする。例えば $J_k$ を全成分が $1$ の行列として $(I+J_k)/(k+1)$ が使える。$D=\operatorname{diag}(d_1,\ldots,d_k)$ の対角成分はすべて $0<d_i<c$ を満たし、少なくとも二つは異なるとする。$E=cI-D$ とおき、$t>0$ に対し

```math
a=tD\otimes R^{\otimes(N-1)},\qquad b=tE\otimes R^{\otimes(N-1)}
```

と定める。両者は正定値で可換である。$R$ の最大固有値は、各行の和による上界を定数ベクトルが達成するため $1$ である。よって

```math
\operatorname{tr}(e^ae^b)=\operatorname{tr}(e^{a+b})\le k^N e^{tc}.
```

次に $M_D=T(a)/t$、$M_E=T(b)/t$ とおき、最大固有値をそれぞれ $L,M$ とする。$L+M>c$ を示すために、定数単位ベクトル $u=k^{-N/2}\mathbf 1$ に $M_D$ を作用させる。多重添字 $i=(i_1,\ldots,i_N)$ に対応する成分は $u_i\sum_j p_j d_{i_j}$ になる。$i$ を一様に選べば、各 $d_{i_j}$ は独立で、平均 $\mu$、分散 $\sigma^2>0$ は共通である。そこで $v=\sigma^2\sum_j p_j^2$ と書けば、

```math
u^TM_Du=\mu,\qquad u^TM_D^2u=\lVert M_Du\rVert^2=\mu^2+v.
```

$E$ に替えると平均は $c-\mu$ になり、分散は変わらない。スペクトル定理から $M_D^2\preceq L M_D$、$M_E^2\preceq M M_E$ なので、

```math
L+M\ge c+\gamma,\qquad \gamma=\frac{v}{\mu}+\frac{v}{c-\mu}>0.
```

残るのは最大固有ベクトルの重なりである。$M_D$ の全成分が非負なので、レイリー商を最大にする実単位ベクトルの各成分を絶対値に替えても最大値を保つ。こうして得た非負の固有ベクトルは、実は全成分が正である。実際、$M_D^2$ には正の確率をもつ異なる二つの位置から来る交差項がある。二つの位置で因子は $DR$ と $RD$、残りの位置では $R^2$ で、いずれも全成分が正だからである。$M_E$ についても同じことが言える。

この二つのベクトルを先頭に置いた正規直交固有基底を $(v_i),(w_j)$、対応する固有値を $\lambda_i,\eta_j$ とする。$\alpha=|v_1^T w_1|^2>0$ であり、

```math
\operatorname{tr}(e^{tM_D} e^{tM_E})
=\sum_{i,j} e^{t(\lambda_i+\eta_j)}|v_i^T w_j|^2
\ge \alpha e^{t(L+M)}.
```

よって比は $\alpha k^{-N} e^{t\gamma}$ 以上である。元の問題の一様平均では $v=\sigma^2/N$ となる。

## 証明 3：逆に比をゼロに近づける

同じ位置と確率を使い、今度は $D=\operatorname{diag}(2,1,\ldots,1)$、$R=\operatorname{diag}(1,2,1,\ldots,1)$、$a=b=tD\otimes R^{\otimes(N-1)}$ とする。$D$ の位置を決めると、対角成分が最大になる添字は、その位置だけが $1$ で他はすべて $2$ という一通りしかない。残りの対角成分は $t2^{N-1}$ 以下である。

したがって $p_{\max}=\max_j p_j<1$ とおけば、$T(a)$ の各対角成分は $t2^{N-1}(1+p_{\max})$ 以下になる。分母には $e^{2t2^N}$ という項があるから、比の上界は

```math
k^N\exp\big(-t2^N(1-p_{\max})\big)\longrightarrow 0
```

となる。

## 元の不等式が成り立つ場合

**平均後**の $T(a)$ と $T(b)$ が可換なら、次の評価が成り立つ。

```math
\operatorname{tr}(e^{T(a)} e^{T(b)})
=\operatorname{tr}(e^{T(a+b)})\le \operatorname{tr}(e^{a+b})
\le \operatorname{tr}(e^ae^b).
```

最初の不等号には、$T(a+b)$ の固有基底でスカラーのイェンセンの不等式を使う。各固有値は、置換の確率と基底間の内積の絶対値の二乗を重みにした $a+b$ の固有値の平均である。全固有値について足すと、基底変換行列の各列の長さが $1$ であることから結論が出る。最後は [Golden–Thompson の不等式](https://arxiv.org/abs/1408.2008) である。特に、両方のテンソルの全因子が同一の局所基底で対角なら、平均後も可換である。

## Lean で検証した範囲

[Proof.lean](Proof.lean) の名前空間は `TensorSymmetrization`。

- `Exact.counterexample` は複素行列上で元の不等式の反例を証明する。入力はクロネッカー積として定義し、半正定値性、可換性、行列指数関数を使った狭義不等式までを検証する。`Exact.symm₂` は元の行列と、二つの因子を入れ替えて行と列の添字を同時に付け替えた行列との平均である。
- `Exact.exp_projector` は冪等行列のスカラー倍に対して指数関数を冪級数から評価する。`Exact.trace_before` と `Exact.trace_after` がトレースの値 $514$ と $586$ をそれぞれ与える。
- `weighted_variance` は、互いに直交しノルムが等しい中心化後の座標について、二次モーメントの式を示す。ここでは $f_j(i)=k^{-N/2}(d_{i_j}-\mu)$ とする。
- `spectral_gap` は二つのモーメント評価から最大固有値の和の下界を導く。`exceeds_target` は分子と分母のスペクトル評価のもとで、任意の $K\ge0$ に対して $t\ge Kk^N/(\alpha\gamma)$ なら比が $K$ を超えることを示す。

一般の次元で必要となるテンソルと固有値の議論、比がゼロに近づく例、平均後に可換な場合の証明は本文で扱う。
