# 非可換トレース不等式が成り立つスペクトル範囲

[English](solution.en.md) · [Leanの証明](Proof.lean)

## 元の問題

[MathOverflow 431996](https://mathoverflow.net/questions/431996/a-matrix-inequality) の問いは、半正定値な $A,B,C$ が $A+B=I$ を満たすとき、任意の $0<s<1$ で

```math
\operatorname{tr}\big((CAC)^{1+s}B\big)\le\operatorname{tr}\big((CBC)^s CAC\big)
```

となるか、というもの。元の問いにはスペクトル幅の制限も可換性の仮定もなく、コメント欄では右辺に係数 $s^s(1-s)^{1-s}$ を付けた強い版も話題になっている。ここでは、下のスペクトル比の条件のもとで係数なしの不等式を示す。

## 要旨

二つの行列の可換性を仮定せず、固有値の最大値と最小値の比が $97+56\sqrt3$ 以下なら、指定のトレース不等式が成り立つことを示す。平方根の場合だけで候補の値が見え、他の指数で条件が厳しくならないことを解析で確かめる。この値の最適性は、ここで使う行ごとの評価についてのものである。

## 定理

$A,B,C$ を有限次元の複素半正定値作用素、$A+B=I$ とし、$X=CAC$、$Y=CBC$ と置く。$C$ の台に制限した $Y$ のスペクトルが $[m,M]$ に含まれ、$m>0$、$M/m\le97+56\sqrt3$ なら、すべての $0<s<1$ について

```math
\operatorname{tr}(X^{1+s}B)\le\operatorname{tr}(XY^s).
```

この定数は、以下で使うスカラーの行評価に関して最良である。

## 発想を追う

$X$ と $Y$ を同時に対角化しようとすると非可換な場合を扱えないので、まず $X$ の固有基底だけを取る。その基底ベクトルを $Y$ の固有基底に展開すると、係数の絶対値二乗が $Y$ のスペクトル上の確率分布になる。下の行評価で、$X$ の固有値を $x$、この分布の平均を $q$ とおけば、$B$ の対角成分は $q/(x+q)$ 以下に抑えられる。すると多数の固有値を個別に扱う代わりに、「平均 $q$ を固定したとき、凹関数 $y^s$ の期待値を最小にする分布は何か」という問題に帰着する。答えは区間の両端だけに質量を置く分布である。

まず指数 $1/2$ を見ると、平方根の弦と相加相乗平均だけで境界が出る。残る問いは「他の指数の方が厳しくないか」。そこで、指数を $1/2$ の左右で反転しても値が変わらないことを使い、四階導関数で両側をまとめて押さえる。

### 先に平方根で境界を読む

$y\in[u^2,v^2]$、$0<u\le v$ なら弦の評価から $(u+v)\sqrt y\ge y+uv$。平均と相加相乗平均を取り、

```math
 \mathbb E\sqrt y\ge\frac{q+uv}{u+v}\ge\frac{2\sqrt{uv}\sqrt q}{u+v}.
```

対する $\sqrt{x}\,q/(x+q)$ の最大値は $x=q$ で $\sqrt q/2$。従って $u+v\le4\sqrt{uv}$ が十分で、固有値比 $R=v^2/u^2$ に直すと $R\le(2+\sqrt3)^4$ となる。

## 証明：作用素からスカラーへ

$X$ の固有値 $x$ に属する単位固有ベクトルを $e$ とし、$q=\langle e,Ye\rangle$、$b=\langle e,Be\rangle$ と置く。$x=0$ の行はどちらのトレースにも寄与しないので、$x>0$ とする。さらに

```math
w=ACe,\qquad c=\langle e,Ce\rangle,\qquad d=\operatorname{Re}\langle e,ACe\rangle.
```

と置くと $Cw=xe$、$C^2=X+Y$ である。$P=I,C,A$ の順に、実双線形形式 $(u,v)\mapsto\operatorname{Re}\langle u,Pv\rangle$ にコーシー・シュワルツの不等式を使うと、

```math
c^2\le x+q,\qquad x^2\le cxd,\qquad d^2\le (1-b)x.
```

ここでベクトルの組はそれぞれ $(e,Ce)$、$(e,w)$、$(e,Ce)$。中央の式では $\langle w,Cw\rangle=xd$ を使った。$x>0$ だから $x\le cd$、従って $x^2\le (x+q)(1-b)x$ となり、

```math
(x+q)b\le q.
```

を得る。$C$ の逆行列は不要である。

$Y$ の正規直交固有基底 $(v_j)$ と対応する固有値 $y_j$ に対し、重み $|\langle e,v_j\rangle|^2$ の和は $1$。$Y$ は $\ker C$ 上で消え、その直交補空間ではスペクトルが $[m,M]$ に含まれる。従って区間外の固有値に対応する $v_j$ は $\ker C$ に属する。このとき $Xv_j=0$ かつ $x>0$ なので重みはゼロである。よってこの分布に従う確率変数 $y$ は確率 $1$ で $[m,M]$ に入り、平均は $q\ge m>0$ となる。

この行のトレースへの寄与はそれぞれ $x^{1+s}b$ と $x\,\mathbb E[y^s]$。従って、次を示せば十分である。

```math
\frac{x^s q}{x+q}\le\mathbb E[y^s].
```

## 証明：全指数を一つの区間で扱う

$x,q,y$ を $m$ で割り、正規化した区間を $[1,R]$ まで広げる。ここで

```math
R=(2+\sqrt3)^4=97+56\sqrt3,\qquad a=\tfrac12\log R,\qquad \cosh(a/2)=2.
```

$t=1-s$ と置く。区間の両端で $y^s$ のグラフを結ぶ弦から $\mathbb E[y^s]\ge\alpha+\beta q$ が得られる。係数は

```math
\alpha=\frac{R-R^s}{R-1}=\frac{e^{as}\sinh(at)}{\sinh a},\qquad
\beta=\frac{R^s-1}{R-1}=\frac{e^{-at}\sinh(as)}{\sinh a}.
```

である。$x+q$ と $\alpha+\beta q$ に重み付き相加相乗平均の不等式を使うと、

```math
\frac{x^s q}{x+q}\le s^s t^t q^s,\qquad
\alpha+\beta q\ge\frac{\alpha^t\beta^s}{t^t s^s}\,q^s.
```

従って $t\log\alpha+s\log\beta\ge2(s\log s+t\log t)$ を示せばよい。係数を代入すると指数関数から来る項が消え、次の式と同値になる。

```math
D(s):=F(s)+F(1-s)-\log\sinh a\ge0,\qquad
F(u)=u\log\frac{\sinh(au)}{u^2},\quad F(0)=0.
```

$u\downarrow0$ のとき $\sinh(au)/u\to a$、$u\log u\to0$ だから、$F$ は原点でも連続である。$D(1)=0$ であり、$\sinh a=4\sinh(a/2)$ から $D(1/2)=0$。対称性より $D'(1/2)=0$ でもある。

$u>0$ に対し $z=au$ と置き、四階まで微分して平方完成すると、

```math
\begin{aligned}
-u^3\sinh^4 z\,F^{(4)}(u)
&=4z^2(z\cosh z-\sinh z)^2\\
&\quad+4\sinh^2 z\,(\sinh^2 z-z^2)+2z^4\ge0.
\end{aligned}
```

最後の不等式では $\sinh z\ge z$ を使った。従って $F'''$ は非増加であり、$1/2\le s<1$ では $D'''(s)=F'''(s)-F'''(1-s)\le0$。つまり $D''$ はこの範囲で非増加となる。

もし $1/2<s<1$ で $D(s)<0$ なら、$[1/2,s]$ と $[s,1]$ に平均値の定理を適用すると $1/2<p<s<r<1$ で $D'(p)<0<D'(r)$ となる点がある。さらに $[1/2,p]$ と $[p,r]$ に同じ定理を適用すると、$D''$ が負の値を取った後に正の値を取ることになり、矛盾する。残りの半区間は対称性で従う。これで各行の評価が得られたので、$x$ を掛けて全行で和を取れば定理が従う。

## 行評価の最適性

$u=\sqrt m$、$v=\sqrt M$ と置く。定理の境界を超えると $(u+v)^2>16uv$ となる。$u^2,v^2$ にそれぞれ確率 $v/(u+v),u/(u+v)$ を割り当てると $q=uv$。$s=1/2$、$x=q$ として、

```math
\mathbb E\sqrt y=\frac{2uv}{u+v}<\frac{\sqrt{uv}}{2}=\frac{\sqrt{x}\,q}{x+q}.
```

従ってスカラーの行評価は破れる。ただし、これらの値を実際の行列で実現できるとは限らず、行列不等式そのものへの反例ではない。

## Leanで検証した範囲

[Proof.lean](Proof.lean) の `trace_inequality` が定理全体に対応する。`spow` はスペクトル分解によるべき、`SupportedBand` は $C$ の核の固有ベクトルを除いたスペクトル条件を表す。`matrix_of_row_test` で作用素から行評価に帰着し、`window_all` と `row_test_sharp` で全指数についての上界を示す。`row_test_failure` は、境界を超えると二点分布で行評価が破れることを示す。スペクトル条件を課さない元の問いは、ここでは解決していない。

## 記録にある着想

$X=CAC$、$Y=CBC$、$C=(X+Y)^{1/2}$ という置換は [元投稿の Joseph Van Name のコメント](https://mathoverflow.net/questions/431996/a-matrix-inequality) にある。初期の二固有値版では、固有基底での展開と重み付き相加相乗平均に加え、二点上なら $y^s$ が一次式と一致することを使った。当初あったトレースの並べ替えの誤りは、のちに作用素ノルム評価へ差し替えた。一般のスペクトルへ広げる段階で、端点混合による行評価の最適化に移り、鋭い境界 $97+56\sqrt3$ を得たあとで、全指数を扱う16倍の配列版を Lean で形式化した。本文はその後、全体の形式化にあたって簡略化した証明である。コーシー・シュワルツの不等式を三度使って逆行列を避け、対数の項をまとめて四階導関数の符号を直接確かめた。

## 参考文献・形式化

[MathOverflow 431996](https://mathoverflow.net/questions/431996/a-matrix-inequality)（元問題）。
