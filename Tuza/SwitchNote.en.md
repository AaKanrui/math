## Where a boundary charge can occur

Fix an optimal triple $(O,A,P)$ and its sources $Q$. Let $J\in A$ have root $R$, and suppose no source meets $R$. Consider a triangle $W$ with these three edges:

- a red gate of $J$;
- a blue edge $e$ on an unpaired root, belonging to a source $q$ with a free page;
- an edge outside $E(O)\cup E(A)\cup E(P)$.

Then **$q$ is not private**. If $q$ is a link, **$R$ is light**: its spine is its only occupied edge. Throughout, triangles meet when they share an edge.

### A face away from the page

If $q$ were private, its tetrahedron would have no edge in $E(A)$ and would meet $P$ only in $q$. At most one of its vertices lies on $J$, since any two would give a common edge. Choose a face missing all vertices of $J$. It avoids every triangle meeting $J$: each edge of such a triangle has an endpoint on $J$. In particular it avoids $R$ and $W$.

Flip $J$ and $R$. The chosen face still has two blue edges, and $W$ now has two as well. Both avoid the new outer pages and all sources other than $q$. Those sources keep their colors because $R$ was untouched. Replacing $q$ by the two triangles increases $p$, a contradiction.

### Counting incidences instead of ordering a path

Suppose now that $q$ is a link. For $T\subseteq Q$ let $N(T)$ comprise the unpaired roots meeting $T$. We have $|N(T)|\ge |T|$: remove all paired roots and $N(T)$ from $O$, and insert $A$ and $T$. This is a packing, so it has size at most $k$.

Start with $S=\{q\}$. Since $q$ is a link, $|N(S)|=|S|=1$. Adjoin any source outside $S$ meeting $N(S)$, as long as one exists. A source has just two blue edges, so each step adds at most one new unpaired root. The inequality forces it to add exactly one. At termination put $U=N(S)$ and $X=Q\setminus S$. Then $|U|=|S|$, the sources in $X$ avoid $U$, and every source in $S\setminus\{q\}$ has both blue edges on $U$.

We need one test. For a packing $M$ and a maximum packing $D$, write $I(M,D)=|E(M)\cap E(D)|$. Let $n_i$ count members of $M$ with $i$ edges in $E(D)$. Since $n_0=0$,

$$
2|M|-I(M,D)=n_1-n_3\le a.
$$

Equality forces $n_1=a$ and $n_3=0$. The $a$ one-blue triangles then serve as outer pages, leaving at most $p$ two-blue triangles by global optimality. Thus if $|M|=a+p$ and $I(M,D)\le a+2p$, no triangle with at most two edges in $E(D)$ can be added to $M$: the enlarged packing would still attain equality and be too large.

Take

$$
O'=(O\setminus U)\cup(S\setminus\{q\})\cup\{W\},
\qquad M=A\cup X\cup U.
$$

These are packings of sizes $k$ and $a+p$. Indeed, the only old blue edge of $W$ lies on $U$, and $W$ meets $P$ only at $q$. Counting the contributions of $A,X,U$ in this order gives

$$
I(M,O')\le (a+1)+2|X|+\bigl(2(|S|-1)+1\bigr)=a+2p.
$$

The two extra units come from $W$: one gate on $J$ and one edge on $U$.

Let $F$ be a free page of $q$. It meets $R$ by the single-position flip: otherwise $F$ and $W$ would replace $q$ after that flip. Indeed $F$ avoids $W$ because it misses $A$, its blue edges are unoccupied, and its red base lies in $E(P)$. It also avoids $P\setminus\{q\}$. Thus $F$ meets none of the insertions in $O'$ and has at most two edges in $E(O')$. If it avoided $U$, it could be added to $M$, contrary to the test.

The two old blue edges of $F$ therefore lie on $R$ and $U$. Replacing $R$ in $O'$ by $F$ gives another maximum packing $O''$. This loses the spine on $J$ and adds just one edge on $U$, so $I(A,O'')\le a$ and $I(M,O'')\le a+2p$.

If some $Y\in P$ met $R$, it would lie outside $Q$ and avoid every insertion. It loses at least one blue edge, so it has at most two edges in $E(O'')$. Testing $A\cup\{Y\}$ against $O''$ forces at least two, since $2(a+1)\le I(A\cup\{Y\},O'')+a$. Hence $Y$ lost no edge on $U$. It avoids $A$, $X$ and $U$, so we could add it to $M$. This final contradiction proves that $R$ is light.

