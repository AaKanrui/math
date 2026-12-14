# 可換なブロックの最良下界と、可換に近いだけでは足りない理由

[English](solution.en.md) · [Leanの証明](Proof.lean)

## 元の問題

[NicoleのMathOverflow #396612](https://mathoverflow.net/questions/396612/find-a-uniform-lower-bound-for-a-positive-semidefinite-matrix-inequality) では、$d\times d$ の実対称半正定値行列を並べた $H=\operatorname{diag}(H_1,\dots,H_m)$ を考える。$x=(x_1,\dots,x_m)$ に対し、各成分から平均を引く作用素を $M$ とする。

```math
\bar x=\frac1m\sum_{i=1}^m x_i,\qquad (Mx)_i=x_i-\bar x.
```

$\mu>0$ を固定する。$H$ によらない定数 $t>0$ で

```math
(H+\mu M)^2\succeq t\mu^2 M^2
```

を満たすものはあるか。$\succeq$ は左辺から右辺を引いた行列が半正定値であることを表す。二乗する前の行列はいずれも対称なので、すべての $x$ について $\|(H+\mu M)x\|^2\ge t\mu^2\|Mx\|^2$ が成り立つかと聞いても同じである。$m=1$ では $M=0$ なので、以下 $m\ge2$ とする。

## 要旨

$4\times4$ 行列で反例が作れる。さらに $m,d\ge2$ をどのように固定しても、すべてのブロックが正定値で、固有値が重複度まで一致し、しかも同じ行列に収束する例で下界が破れる。一方、ブロック同士が可換なら最良定数は $1/m$。可換性を仮定しなくても、正のスカラー行列からの相対誤差を抑えれば別の下界が得られる。

## 定理

$m\ge2$、$d\ge1$、$\mu>0$ を固定し、次の商を考える。

```math
Q(H,x)=\frac{\|(H+\mu M)x\|^2}{\mu^2\|Mx\|^2},\qquad Mx\ne0.
```

互いに可換な半正定値ブロックに限ると、$Q$ の下限は $1/m$ である。可換性を仮定しない場合、下限は $d=1$ なら $1/m$、$d\ge2$ なら $0$ となる。複素エルミート行列でも同じ結論が成り立つ。$H$ を $H/\mu$ に置き換えれば $\mu=1$ の場合に帰着できる。

## 発想を追う

$M$ は平均を消す。ところが $H$ には平均がそのまま見えている。そこで二つのベクトルの第1成分は互いに逆符号にし、第2成分には同じ大きな値を入れてみる。ブロックが作用する方向を少し傾けるだけで、大きな第2成分の一部を第1成分に回し、平均との差をちょうど打ち消せる。

整数 $q\ge2$ と符号 $s=\pm1$ に対し、二つのブロックとベクトルを

```math
H_s=\begin{pmatrix}q^2&sq\\sq&1\end{pmatrix}
=\binom{sq}{1}\begin{pmatrix}sq&1\end{pmatrix},
\qquad x_s=\binom{sq}{-(q^2+1)}
```

とする。$(Mx)_s=(sq,0)^\top$ に対し $H_s x_s=(-sq,-1)^\top$ だから、足すと $(0,-1)^\top$ しか残らない。したがって $Q=1/q^2$。この例では $q$ とともにブロックも大きくなるが、それは本当に必要だろうか。

## 証明：大きさを変えずに下界を破る

$s_1,\ldots,s_m\in\{-1,1\}$ を両方の符号が現れるように選び、その平均を $c$、偏差を $\delta_i=s_i-c$ とする。$r>0$ に対し

```math
v_i=\binom{1}{s_i r},\qquad
P_i=\frac{v_iv_i^\top}{1+r^2},\qquad
x_i=\binom{s_i+(1+r^2)c}{-(2+r^2)/r}
```

とおく。$d>2$ なら残りの座標は零で埋める。$P_i$ はいずれも階数 $1$ の直交射影である。$H_i=P_i$ とすれば、次の三行で商が求まる。

```math
\begin{aligned}
(Mx)_i&=(\delta_i,0)^\top,\\
v_i^\top x_i&=-(1+r^2)\delta_i,\\
((H+M)x)_i&=(0,-s_i r\delta_i)^\top.
\end{aligned}
```

実際、$\|Mx\|^2=\sum_i\delta_i^2=m(1-c^2)>0$ なので $Q=r^2$。$r=1/q$ とすれば有理数だけで計算できる。第1座標軸への射影を $P_0$ とする。成分の二乗和を取れば $\|P_i-P_0\|_{\mathrm F}^2=2r^2/(1+r^2)$ となり、$r\downarrow0$ のときすべての $P_i$ が $P_0$ に収束する。したがって、どの二つのブロックを取っても交換子は零に近づく。

さらに $P_i+r^4 I_d$ に置き換えれば、全ブロックが正定値になり、固有値はどれも $1+r^4$ が一つ、$r^4$ が $d-1$ 個となる。$\|x\|=O_m(1/r)$ だから、残差に加わる項のノルムは $r^4\|x\|=O_m(r^3)$。分母は変わらず、商はやはり零に収束する。一般の $\mu$ に戻すには、各ブロックを $\mu$ 倍すればよい。

## 証明：可換な場合の最良下界

まず実数 $H_i=h_i\ge0$ の場合を考える。$x_i=a+d_i$、$\sum_i d_i=0$ と書く。必要なら $x$ 全体の符号を反転し、平均を $a\ge0$ としてよい。ここで大事なのは、正の偏差は打ち消せないということだ。実際、$d_i\ge0$ なら $d_i+h_i(a+d_i)\ge d_i$ である。

$p_i=\max(d_i,0)$、$b_i=\max(-d_i,0)$ とおく。偏差がすべて零でなければ、正の $p_i$ は高々 $m-1$ 個。よってコーシー・シュワルツの不等式から

```math
\sum_i b_i^2\le\Big(\sum_i b_i\Big)^2
=\Big(\sum_i p_i\Big)^2\le(m-1)\sum_i p_i^2
```

を得る。両辺に $\sum_i p_i^2$ を足すと、$\sum_i d_i^2\le m\sum_i(d_i+h_i(a+d_i))^2$ が従う。等号を実現するには

```math
a=m,\quad d=(1,\ldots,1,-(m-1)),\quad h=(0,\ldots,0,m-1)
```

とすればよい。最後の残差だけが零で、残りはすべて $1$ になる。

複素数なら実部と虚部に分ければよい。互いに可換なエルミート行列には共通の正規直交固有基底があり、全ブロックに同じ基底変換を施す操作と平均を取る操作は交換できる。そこで各座標にいまの評価を適用し、足し合わせる。等号例も一つの座標に埋め込めるので $1/m$ は最良である。

## 可換性に頼らない下界

反例の射影が近づく先は、逆行列をもたない行列だった。では正のスカラー行列に近い場合はどうか。$c>0$、$0\le\rho<1$ とし、$\|(H-cI)x\|\le\rho c\|x\|$ を仮定すると

```math
\|(H+\mu M)x\|^2\ge(1-\rho^2)(2c\mu+\mu^2)\|Mx\|^2
```

が成り立つ。実際、$u=c\|x\|$、$w=\|(cI+\mu M)x\|$ とおく。$M$ は直交射影だから $\langle x,Mx\rangle=\|Mx\|^2$ であり、$w^2-u^2=(2c\mu+\mu^2)\|Mx\|^2$ となる。三角不等式から $\|(H+\mu M)x\|\ge w-\rho u\ge0$。あとは

```math
(w-\rho u)^2=(1-\rho^2)(w^2-u^2)+(u-\rho w)^2
```

を使えばよい。特に作用素ノルムで $\|H-cI\|_{\mathrm{op}}\le\rho c$ なら全ベクトルに対する下界が得られる。交換子が小さいだけの場合と違い、各ブロックに共通する成分への作用も制御できるからである。

## Leanで検証した範囲

[Proof.lean](Proof.lean) の `BlockLower.Plane.counterexample` は、任意の $t,\mu>0$ と任意のブロック数 $m\ge2$ に対し、実平面上の各線形写像が対称半正定値であること、分母が正であること、不等式が狭義に破れることを示す。ユークリッド内積とブロック平均を明示し、`BlockLower.Plane.energy_identity` では商の等式を分母を払った形で証明する。`BlockLower.Plane.square_counterexample` では元の不等式の両辺を作用素の合成として二乗し、二次形式を直接比較する。`BlockLower.Plane.integer_example` と `BlockLower.Plane.projection_distance` は、整数の例の計算とフロベニウス距離の二乗を検証する。

`BlockLower.Plane.positive_definite_counterexample` では $k$ 個の座標を追加し、全ブロックに同じ正のスカラー行列を足すことで、任意の次元 $2+k$ で正定値の反例が存在することを証明する。Leanでは `BlockLower.Plane.small_shift` と `BlockLower.Plane.shift_energy` を使い、不等式の破れ幅から足す量を選んだ。具体的に $r^4$ を使う議論と、固有値や極限についての考察は本文で扱う。

`BlockLower.scalar`、`BlockLower.sharp`、`BlockLower.complexScalar` はスカラー評価、等号例、複素数への拡張を扱う。`BlockLower.jointBasis` と `BlockLower.commuting` は有限次元複素内積空間の可換な作用素に対する証明。`BlockLower.relative_bound` は実内積空間で $y=Mx$、$z=Hx$ に対応するベクトルを取り、$\langle x,y\rangle=\|y\|^2$ を仮定して最後の下界を証明する。

## 記録にある着想

出発点は二つのブロックからなる反例だった。平均と偏差を分けると、平面では共通の座標を利用して偏差を消せる一方、数直線では片方の符号の偏差が必ず残る。後者の議論を可換なブロックに移すのが共通固有基底の役割である。

## 参考文献

Nicole, [Find a uniform lower bound for a positive semidefinite matrix inequality](https://mathoverflow.net/questions/396612/find-a-uniform-lower-bound-for-a-positive-semidefinite-matrix-inequality), MathOverflow, 2021.
