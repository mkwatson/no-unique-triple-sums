# The minimum size of a set with no unique triple sums

Mark Watson

*Abstract.* Let $P$ be the least prime factor of the order of a finite abelian group $G$. We show that the least size of a nonempty set $A\subseteq G$ in which every sum of three elements of $A$ has a second representation, as a multiset of three elements of $A$, is asymptotic to $\tfrac12(\log_5 P)^2$ as $P\to\infty$. The upper bound comes from a known base-five construction, and the content of the paper is the matching lower bound for every such set. We first cover $A$ by pair sums of a small set of letters. We then show that if the cover is smaller than the construction requires, some triple sum has only one representation. Two ideas carry the argument. When a count of pairings is exactly tight, certain fibres must be single points. And relations among the letters can be priced by a determinant bound taken before any letter is eliminated. The proof is formalized in Lean 4.

## 1. The problem

For a nonempty subset $A$ of an abelian group write $r_h(A,t)$ for the number of multisets of $h$ elements of $A$ with sum $t$. Repetitions are allowed. Put
$$
 m_{h,k}(G)=\min\{|A|:\ \varnothing\ne A\subseteq G,\
                r_h(A,t)\ge k\text{ for every }t\in hA\},
$$
with value $+\infty$ if the family is empty. An admissible set is a nonempty subset of $G$ satisfying this condition for triples with quota two. Throughout, $G$ is finite abelian of order greater than one, $P$ is the least prime factor of $|G|$, and logarithms without a base are natural.

*Theorem 1.* For every $\varepsilon>0$ there is a $P_0$ such that, if $P\ge P_0$, every admissible $A\subseteq G$ satisfies
$$
             |A|\ge (\tfrac12-\varepsilon)(\log_5 P)^2,
$$
and there exists an admissible $A\subseteq G$ with
$$
             |A|\le (\tfrac12+\varepsilon)(\log_5 P)^2.
$$

Green [1, Problem 27] records a question of Granville and Kopparty asking for the corresponding minimum for pairs in a group of prime order. Li [2, Theorem 1.1] proved the quadratic logarithmic order in that problem. Cao and Yuan [3, Theorem 1.3] obtained the upper constant with logarithm to base three, and [4, Theorem 1] gives the matching lower bound. For fixed $h,k\ge2$ the coincidence law [5, Theorem 1] gives
$$
 \frac{(\log P)^D}{(\log\log P)^{2D}}\ll_{h,k}m_{h,k}(G)
 \ll_{h,k}(\log P)^D,\qquad
 D=\min\left\{d\ge1:\frac{(hd)!}{(d!)^h h!}\ge k\right\}.
$$
For triples and two representations this gives $D=2$. The construction in [6, §7, remark on higher sums] already gives the upper bound of Theorem 1, by taking its parameter $s=1$ and using a subgroup of order $P$. The contribution here is the matching lower bound for arbitrary $A$.

Where does the base five come from? Suppose $A\subseteq C+C$. A sum of three elements of $A$ is then a sum of six letters of $C$, grouped into three pairs, and regrouping the same six letters gives another representation of the same total unless it leaves the multiset of pair sums unchanged. In §2 we check that every regrouping leaves it unchanged only when five of the six letters are equal. So $C+C$ is admissible as soon as each $x\in C$ has an expression $5x=c_1+\cdots+c_5$ in letters of $C$ using at least two values other than $x$, and base-five digit expansions give such a set with $|C|\approx\log_5P$. This is the upper bound.

For the lower bound we have to show that nothing smaller works. The proof has two halves. First, every admissible set is close to a set of pair sums $V+V$, with $|V|$ linear in $\sqrt{|A|}$ and a small error (Theorem 2). Second, if such a cover exists and $|A|$ is below $\tfrac12(\log_5P)^2$, then some triple sum has only one representation (Theorem 3). The difficulty throughout is that a cover says which pairs may occur, not which pairs do occur.

Write
$$
 s=\sqrt{|A|},\qquad \lambda=\sqrt2\log5,\qquad
 z=(\log s)^{3/5},\qquad u=(\log s)^{1/4}.
$$
For a nonnegative integer $r$ let $B_r(D)$ denote the sums of at most $r$ signed elements of $D$, with repetitions allowed. We distinguish the sumset $mD$ from the multiple $mv$ of a single element $v$. We call a generator adjoined to an error ball a *mark*. A *linear cover* of constant $C$ means
$$
 \begin{split}
 A&\subseteq V+V+B_{r_0}(D_0)+B_{r_1}(D_1),\qquad |V|\le Cs,\\
 |D_0|&\le se^{-9z},\qquad \log(2+r_0)\le e^{4z},\\
 |D_1|&\le se^{-u/4},\qquad \log(2+r_1)\le e^{u/8}.
 \end{split} \tag{1}
$$

*Theorem 2 (cover).* For all sufficiently large $P$, if $A$ is admissible and $\log P>\lambda s$, then $A$ has a linear cover with an absolute constant.

*Theorem 3 (linear covers).* For each fixed $C>0$, admissible sets with a linear cover of constant $C$ satisfy $\log P\le(\lambda+o(1))s$ as $P\to\infty$.

Theorem 2 is needed right up to the threshold, where the ratio $\log P/s$ approaches $\lambda$ from above. There the counting of §4 is exactly tight, and we show that tightness forces the fibres of the cover over doubled letters to be single points, apart from a negligible set of letters (§7). In Theorem 3 we may assume that $\log P/s$ stays a fixed distance above $\lambda$. Then the obstruction is a graph on the letters, the graph of pairs that actually occur, with many more than $\sqrt2\,s$ vertices. We use its edges twice: first to produce short linear relations among the letters, and then to decide which letters to eliminate from them. The key estimate bounds the rank defect of the relations before any letter is eliminated. Eliminating letters maps the relations onto the retained coordinates, so the defect cannot grow (§§8–11).

Sections 3 and 4 give the local arguments. Section 5 builds the graph, starting from a finite contraction lemma whose Lean proof we use as an input, and §6 shows how to discard one part of the graph while keeping enough edges to count on the rest. We prove Theorem 2 in §7 and Theorem 3 in §§8–11. Section 12 describes the formal proof.

## 2. The construction

For the upper bound we take $A=C+C$ as in [6] and call the elements of $C$ letters. Regrouping the six letters of a triple suffices unless five agree. The construction gives a second expression for each $5x$ using a set $C$ of about one letter per base-five digit of $P$.

*Pairing lemma.* Suppose that for each $x\in C$ there is an expression for $5x$ as a sum of five letters in which at least two distinct values other than $x$ occur. Then $C+C$ is admissible provided $C$ is nonempty.

*Proof.* Suppose all pairings of six letters give the same multiset of pair sums. By fixing one pair and cancelling its sum we get the same assertion for any four of the letters. On four letters $a,b,c,d$ the sum $a+b$ must equal one of $a+c,b+d$ and one of $a+d,b+c$. Thus $b=c$ or $a=d$, and $b=d$ or $a=c$. In every case three letters agree. Now take a most frequent letter $x$ among the six. It occurs at least three times, and if two letters differed from $x$ we could take them with two copies of $x$.

Write the total as $5x+y$. In the new expression for $5x$ choose a term $v$ different from both $x$ and $2x-y$. Then $v+y$ is neither $x+y$ nor $2x$, so any pairing of the four remaining terms completes a second representation.

By Cauchy's theorem we may work modulo $P$. We take differences of quotients of $P$ by powers of five so that we can advance the sequence of negative quotients several digits at a time. Set $N=\lfloor\log_5 P\rfloor-2$, $l=\lfloor\sqrt N\rfloor+1$ and put, for $i\ge0$,
$$
 q_i=\lfloor P/5^i\rfloor,\qquad Y_i=-q_i,\qquad R_i=q_i-q_{i+l-1}.
$$
For $C$ take the residues of $R_0,\ldots,R_N$, of $Y_0,\ldots,Y_{l-1}$ and of the $Y_i$ with $0\le i\le N$ and $i\equiv N\pmod l$. Include also the integer interval $[Y_N,R_N]$. Since $25\le q_N\le124$ and $q_{N+l-1}=0$ for large $P$, this interval lies in $[-124,124]$ and contains $[-25,20]$. Thus $|C|\le N+O(\sqrt N)$.

For an interior point $x$ of the interval use $x-1,x+1$ and three copies of $x$. For the two sequences write $d_i=q_i-5q_{i+1}\in[0,4]$. Then
$$
 5Y_{i+1}=Y_i+d_i\quad(0\le i<l-1),\qquad
 5R_{i+1}=R_i+d_{i+l-1}-d_i\quad(0\le i<N).
$$
The initial terms satisfy $Y_0\equiv0$ and $R_0\equiv Y_{l-1}\pmod P$. In either recurrence write the remainder $d$ as $-1+0+1+d$. To reach $Y_N$ start at the unique index in $[0,l-1]$ congruent to $N$ modulo $l$ and use, at each step,
$$
 5Y_{i+l}=Y_i+R_i+d_{i+l-1},
$$
writing the last digit as $-1+0+(1+d_{i+l-1})$. In each case three of the small entries are distinct modulo $P$, so at least two differ from the letter being replaced. This includes the endpoints $Y_N,R_N$. The lemma and $|C+C|\le |C|(|C|+1)/2$ give the upper bound.

## 3. Passing from points to letters

Given a cover of $A$ by translates of a small error set, we choose a triple of points so that every second representation of its sum must change the centres of the translates. For centres given by sums of letters we then vary one input letter at a time to see how much of the output is needed to account for it. Our first application will be to remove extra centres from a cover by pairs.

Throughout the lower bound we work along sequences with $P\to\infty$ and $\log P\ge\lambda s$, passing to subsequences as needed. Then $s\to\infty$. Indeed, index coordinates by the points of $A$ and form the integer rows recording all equalities of triples, with the multiplicities on one side subtracted from those on the other. If their rational span contained no difference of two distinct coordinate vectors, a generic rational functional annihilating the rows would separate the points. Three copies of its unique maximum would have no second representation. Thus some such difference lies in the span. A nonsingular minor using all basis rows clears denominators, so its determinant kills a nonzero difference in $G$. This is impossible for bounded $s$ and large $P$, since the entries are bounded and every nonzero element has order at least $P$.

An alphabet is a set $V$ of letters in $G$. A word is a multiset of letters, and its slots are the individual occurrences. In a cover $A\subseteq C+E$ the elements of $C$ are centres, often sums of words. The *fibre* at $c$ is $A\cap(c+E)$, and $c$ is *occupied* if this fibre is nonempty. We use the same language for a pair of letters with sum $c$, calling $(a,a)$ a loop.

An error set contains zero and is symmetric. Call a sum $E=\sum_\nu B_{r_\nu}(D_\nu)$ of a bounded number of balls *cheap* if
$$
                 \sum_\nu |D_\nu|\log(2+r_\nu)=o(s).
$$
Then $\log|\lceil Ms\rceil E|=o(s)$ for each fixed $M$. Indeed, with $b=|D|>0$,
$$
 |B_t(D)|\le {t+2b\choose 2b}\le [e(1+t/(2b))]^{2b}.
 \tag{2}
$$
Apply (2) with $t=\lceil Ms\rceil r$ and use $b\log(1+s/b)=o(s)$ for $b=o(s)$. In particular we may adjoin $o(s)$ marks at bounded radius. For the balls in (1) even polynomial dilations preserve cheapness.

Write $x\simeq y$ when $x-y$ lies in the error under consideration. A *round* starts with a cover and fixed descriptions of the points. The error defining the fibres stays fixed for the round. To test equalities we use successively larger errors, allowing for both previous errors whenever we subtract two equalities. Whenever cheapness is assumed, one common cheap sum of balls must accommodate the errors for all letters at once, including those in the substitutions of §4.

### Exiting three fibres

*Exit lemma.* Suppose that for some integer $m>0$
$$
                 |3mE|<P,\qquad |mE|^2<(3/2)^m.                \tag{3}
$$
Then in any product of three nonempty subsets of translates of $E$ some ordered tuple is unique in that product for its sum.

*Proof.* Call a product closed if no such tuple exists. If a closed product exists, take a minimal closed subproduct with nonempty factors. Suppress singleton factors, leaving $r=2$ or $3$ sets $U_j$. Fix $v\in U_1$. For $x\in\sum_j m_jU_j$ let $C$ count the tuples of subtotals $z_j\in m_jU_j$ with sum $x$. We claim that if no expression for $x$ uses $v$ in the first subtotal, then $C\ge(r/(r-1))^{\min_j m_j}$.

We induct on $\sum_j m_j$, the assertion being immediate if any $m_j=0$. Let $X_j$ consist of the terms usable in subtotal $j$ in some expression for $x$. Since $v\notin X_1$, minimality gives a tuple $(a_j)$ unique for its sum in $\prod_j X_j$. No expression for $x$ can use all the $a_j$ in their respective subtotals. Otherwise a replacement in $\prod_j U_j$ would itself belong to $\prod_j X_j$.

For each $j$ subtract $a_j$ from $x$ and decrease $m_j$ by one. The prohibition on $v$ persists, since we can add $a_j$ back. This addition injects the resulting tuples of subtotals, say $C_j$ in number, into the original set of $C$ tuples. Membership in all $r$ images would allow us to use all the $a_j$ at once, by choosing the expressions for the subtotals separately. Hence $(r-1)C\ge\sum_j C_j$, proving the claim.

Take all $m_j=m$. The first $r-1$ subtotals determine the last, so $C\le |mE|^{r-1}$. By (3) every total can therefore use $v$. Replacing $v$ by another member of $U_1$ translates the whole sumset into itself by a nonzero element. It must contain an orbit of size at least $P$, though it lies in a translate of $3mE$.

Now take three occupied centres, possibly repeated. Choose the tuple given by the lemma in the product of their fibres, then a different multiset for its sum by admissibility. Its output centres cannot give the original multiset of centres, for we could then permute the output back into the product. We call such a change an *exit*. Both the fibres and the output cover use the same $E$. Taking the product $A^3$ also shows that (3) precludes containment of $A$ in a translate of $E$.

### Matching a variable letter

*Matching lemma.* Let the alphabet $V$, a list of shifts $g$ and the integer $d\ge2$ have polynomial size in $s$. Consider
$$
                 g+y\simeq a_1+\cdots+a_q,\qquad
                 y,a_i\in V,\quad 0\le q\le6.                  \tag{4}
$$
After adjoining $O((1+|V|/d)\log s)$ marks and increasing the radius by an absolute factor, we may exclude $O(d^{42})$ translates of the enlarged error for $y$ per shift. Outside them either one output slot is close to $y$ (a *match*) or a sublist of at most $q-2$ slots has sum close to $g$ (a *miss*). In the first case discard the matching slot, in the second the complement of the sublist. In either case the discarded block represents $y$ up to the combined error.

*Proof.* We adapt [4, Lemma 7] to six slots. Include every residual equation obtained by fixing some output slots and subtracting their sum from $g$. For each equation take a maximal disjoint family of supports of solutions, counting $y$ and all free letters in the support. If there are fewer than $d^7$ supports in the family, their union is a hitting set of size at most $7d^7$ for all solutions.

For the equations with at least $d^7$ disjoint supports we can mark one whole support in each equation simultaneously. Start with $d^7$ disjoint supports per equation and group them in batches of $d$. A common sample of $O((1+|V|/d)\log s)$ letters meets the union of each batch of nonempty supports, by the union bound. Retain one hit support per batch and erase the marked letter from it, retaining an empty support instead if available. Since a support contains at most seven letters, after seven stages one support per equation has been exhausted. Its solution shows that the residual shift is close to zero. Hence for any solution we have a miss if at least two slots are free and a match if one is free.

With no free slots the equation confines $y$ to one translate. Otherwise, in the hitting set case, exclude the hitting letters as choices for $y$. Some free slot must now contain a hitting letter, so branch on its position and value. Both the number of branches and the number of exclusions at a node are $O(d^7)$. Starting with one translate at zero free slots gives $O((d^7)^6)$ translates at depth six.

To cancel several variables choose them in reverse order of cancellation. The shift for each choice then depends only on choices already made. Prepare the marks in advance for all permitted shifts and lengths, starting each step with the previous residual error. Our shifts are bounded signed sums from polynomially many letters and points. Call a letter isolated at a given error if no other letter differs from it by an element of that error. Testing isolation at twice the largest error used, including any divisions in §4, ensures that each exceptional translate excludes at most one isolated candidate and that matches to isolated letters are exact.

### Absorbing single letters

A *pattern* specifies which pairs of letters are permitted in a cover. On $V=W\sqcup K\sqcup I\sqcup J$, with $0\in W$, we allow a pair with an end in $W$, or one joining $K$ to $K\cup J$. Its set of sums is
$$
                 \mathcal P=(W+V)\cup(K+(K\cup J)).           \tag{5}
$$
Thus $V\subseteq\mathcal P$. Any repartition of the slots of a positive number of permitted pairs into pairs contains a permitted pair. Indeed this holds if a $W$ occurs. Otherwise all slots are in $K\cup J$ and at least half are in $K$.

*Absorption lemma.* Suppose $A\subseteq(\mathcal P\cup S)+E$, where $S$ is a list of additional centres, called singles. Let $V,S$ and the integer $d\ge2$ have polynomial size, suppose (3) holds and let $|S|\gg d^{42}$ with sufficiently large implied constant. In one round we can reduce $|S|$ to at most $7/8$ of its size, multiplying the radius by an absolute constant and adding $O((1+(|V|+|S|)/d)\log s)$ marks.

*Proof.* Delete empty fibres and prepare two matching steps on $V\cup S$. Measure closeness at a sufficiently large constant multiple of the resulting test error. If at least a quarter of the remaining singles have a distinct close neighbour in the list, take a maximal separated subset at twice this distance. At least half of those with neighbours are lost, since survivors among them have distinct deleted neighbours. The survivors cover the deleted fibres after a bounded dilation.

Otherwise, unless at least half the list consists of isolated singles far from $\mathcal P$, at least a quarter can be absorbed directly into $\mathcal P$. In the remaining case choose three such isolated singles $x,y,z$ in that order, avoiding the exceptional translates for $y$ at shift $x$ and for $z$ at shift $x+y$. In an exit cancel $z$ and then $y$. Their discarded blocks and the residual block for $x$ each represent the corresponding single up to the accumulated error.

If the output has $t$ singles it has $6-t$ slots. A block without a single needs at least two slots since zero and $V$ lie in $\mathcal P$. If $u$ blocks contain singles then $6-t\ge2(3-u)+u=6-u$, while $u\le t$. Hence each single is alone and all other blocks are pairs. If any pairs remain, our repartition observation puts a single close to $\mathcal P$. Otherwise isolation forces the original three singles, contrary to the exit.

For lists and alphabets of size $O(s^{1.002})$ take $d=\lceil s^{.01}\rceil$. In $O(\log s)$ rounds the remaining $O(s^{.42})$ singles may be added to the error at radius one. This costs $O(s^{.992}\log^2 s)$ marks in all and a polynomial dilation. Stopping at $L\gg s^{.42}$ costs a dilation polynomial in $2+|S|/L$.

For $O(s)$ singles when only fixed dilations are allowed, first take $R$ fixed rounds. At most a fraction $(7/8)^R$ remains unless the stopping threshold has been reached. Take the limit in $s$ first, then let $R$ grow along a diagonal sequence. Add the remaining $o(s)$ singles at radius one after all dilations. This convention applies also to the pattern $\{0\}$ alone.

## 4. Counting letters and pricing substitutions

We now bound the number of sums that an alphabet can represent. If a repeated letter can be replaced by other letters, its multiplicity can often be reduced to a single digit. We shall also want to eliminate letters by writing them in terms of others. Individual relations may disappear under this substitution, so we estimate their rank before making it.

Say that $F$ has *cost at most* $c$ if $\log|\lceil Ms\rceil F|\le(c+o(1))s$ for every fixed $M>0$. For an alphabet take $F$ to be its signed ball of radius one.

*Cost obstruction.* If $F$ is an error set of cost at most $c$, where $c<\lambda$, or $c=\lambda$ and $\log P\ge(\lambda+\eta)s$ for some fixed $\eta>0$, then there is no cover
$$
          A\subseteq F+S,\qquad |S|=O(s)                       \tag{6}
$$

*Proof.* The cost bound gives (3) with $m=\lceil20s\rceil$, since $2\lambda<20\log(3/2)$. Apply absorption with pattern $\{0\}$. After any fixed number of rounds the enlarged error is contained in a fixed multiple of $F$ plus a cheap error. This still has cost at most $c$, because the definition allows every fixed $M$. By (2) we can make the additional cost of the survivors arbitrarily small by taking sufficiently many rounds. The resulting single translate satisfies (3), a contradiction.

A *rule* at $v$ replaces $b_v$ copies of $v$ by a different multiset of $b_v$ letters with the same sum up to error. Call $b_v$ the *radix*. We use $2\le b_v\le5$ for now and pad shorter words with zero. A root is a letter at which no rule is required. We consider $O(s)$ letters with $o(s)$ roots, including zero. We assume that the nonroots are isolated from every other letter even when differences are multiplied by any fixed positive integer and tested at any required fixed multiple of the error. We explain below how to arrange this by including exceptions among the roots.

### Paths to roots

*Path lemma.* Draw arrows from each nonroot to the letters of its replacement. After adding $o(s)$ roots every letter reaches a root. The rows of the original rules, written as differences of multiplicity vectors, have rational rank at least $|V|-o(s)$.

*Proof.* Consider a minimal nonempty set of nonroots closed under the arrows. Every vertex in it reaches every other, since the vertices reachable from any one vertex form a closed set. A singleton is impossible because the rule changes the word. Fix one vertex and subtract its value from all the others. The rule equations on the others now have a nonsingular square matrix. Indeed in the homogeneous system each value is the average of its successors, with the fixed vertex assigned zero. A positive maximum or a negative minimum would propagate to that vertex.

For a set of bounded size, multiplying by the adjugate would therefore put a bounded positive multiple of a difference of distinct letters in a bounded multiple of the error, contrary to isolation. The minimal closed sets are disjoint, so for each fixed $D$ there are at most $|V|/D$ of them once all have size greater than $D$. Choose a root in each and let $D$ tend slowly to infinity. Every vertex now reaches a root, since otherwise its reachable set contains a minimal closed set of nonroots. The same maximum argument with all roots set to zero gives a nonsingular minor on the remaining nonroots.

### Digits

*Digit lemma.* For rules with cheap errors the cost of the alphabet is at most
$$
                       s^{-1}\sum_{v\ \mathrm{not\ a\ root}}\log b_v+o(1).
                       \tag{7}
$$
More precisely, a single translate of the entire signed ball of any given linear radius lies in the digit box $0\le e_v<b_v$ plus an error of logarithmic size $o(s)$. Here the box denotes the sums $\sum e_vv$ over nonroots.

*Proof.* We first bound how many replacements are needed to reduce an unsigned word to digits. Group the letters by distance to the roots modulo $D$ and make a least populous class roots as well. Every shortest path to an old root now meets a root within $D$ steps. For a letter at new distance $d$ assign potential $6^D-6^{D-d}$. At least one successor has distance at most $d-1$ and each other successor contributes at most $6^D$. Thus a replacement decreases the total potential by at least $(6-b_v)6^{D-d}$. A word of length $L$ takes at most $6^DL$ steps.

For a signed word first reduce its negative part, setting root terms aside. Translate by $\sum_v(b_v-1)v$ over the new nonroots. Each negative digit has now become its nonnegative complement, so we can reduce the resulting unsigned word once more. Outside the box we have only $O(s)$ signed root terms and $O(6^Ds)$ errors. For fixed $D$ the latter contribute $o(s)$ to the logarithm, and the extra $|V|/D$ roots contribute $o_D(1)s$ by (2), with $o_D(1)\to0$ as $D\to\infty$. Let $D$ grow slowly. If the errors already have cost $c$, the same inclusion charges $c$ once for all of them together.

### Rank before expansion

The rule $2a\simeq v+0$ illustrates the difficulty with counting after substitution. It becomes an identity if we expand $v$ as $a+a$ and delete zero. We shall keep track of the dimension lost in passing to the smaller alphabet.

*Price lemma.* Suppose $A\subseteq V+V+E$. Retain $B\subseteq V$ and write each $v$ up to error as a word on $B$ with multiplicity vector $p_v$, taking $p_a$ to be the coordinate vector $e_a$ for $a\in B$. Assume one cheap sum of balls contains $E$ and all rule and expansion errors. A *price* is a weight $c_a\in[c_*,1]$ on a retained letter, with $c_*>0$ fixed. The price of a word is the sum of the prices of its occurrences. Suppose each $p_v$ has price at most one. If the rules have common radix $b$, then
$$
              \log P\le |B|\log b+\sum_{a\in B}\log(1/c_a)+o(s).
              \tag{8}
$$
More generally $b$ may be any common bound for the prices of the two sides of each expanded rule. Zero may be represented by the empty word, in which case $B$ denotes the remaining coordinates.

*Proof.* By the path lemma the original rule rows have rank at least $|V|-o(s)$. The linear map $e_v\mapsto p_v$ is onto because each retained coordinate is its own image. Its kernel has dimension $|V|-|B|$, so the projected rank is at least $|B|-o(s)$ irrespective of which rows disappear.

Restore one coordinate for each generator of each error ball, choosing signed multiplicities so that the rows evaluate to zero in $G$. Fix also one word, including errors, for each point of $A$. Start with lifts of independent projected rules and extend to a basis of the span of all lifted rules and all rows recording equalities of triples of points. There are only $|B|+o(s)$ coordinates, so at most $o(s)$ more rows are needed.

As in §3 some difference of words for distinct points lies in this span. Otherwise on the quotient a rational functional avoiding finitely many proper hyperplanes would separate the points, contradicting admissibility at three copies of its unique maximum. Choose a nonsingular minor using all basis rows. Solving on its columns by Cramer's rule shows that the determinant times this difference is an integral combination of the rows. Thus the determinant kills a nonzero group element and has absolute value at least $P$.

To bound the determinant from above expand along its error columns. With $m=O(s)$ rows and $e=o(s)$ such columns there are $\binom me=\exp(o(s))$ terms. For each ball $B_{r_\nu}(D_\nu)$, which we call a pool of errors, divide the corresponding columns by $1+r_\nu$. Each row uses at most a bounded multiple of $r_\nu$ signed generators from that pool, so its normalized error part has bounded Euclidean norm. Hadamard's inequality costs $\exp(O(e))$, and undoing the divisions costs at most $\prod_\nu(1+r_\nu)^{|D_\nu|}=\exp(o(s))$.

Now multiply the retained letter columns by their prices. Each rule row is $b$ times a difference of points of the simplex spanned by zero and the unit vectors. Indeed each side has nonnegative coordinates summing to at most $b$. A triple row has the same description with multiplier six. Omitting columns merely sends some vertices to zero.

A square matrix of differences of simplex vertices has determinant of absolute value at most one. Expand inductively at a row with at most one nonzero entry if there is one. Otherwise every row sums to zero. By multilinearity the bound extends to arbitrary simplex points. Only $o(s)$ rows need the multiplier six. Undoing the price scalings gives (8).

Without expansion we may use the individual multipliers $b_v$, giving (7) as a bound for $\log P/s$. With no rules at all we can use six on every row and omit the rank estimate, obtaining
$$
                          \log P\le |V|\log6+o(s).             \tag{9}
$$

### Changing the error

We specify how we choose alphabets and errors when several limiting estimates are needed together. Below, lower-case letters denoting sizes of parts are limits of cardinalities divided by $s$, after passage to a subsequence. A positive part has positive limiting size.

To minimize such a limit we allow further subsequences and the stated enlargements of the error. For example, with a fixed number of cheap pools choose at step $m$ a term later than the preceding one, within $2/m$ of the infimum, with the cheapness sum divided by $s$ below $1/m$. For estimates at every fixed linear radius impose the first $m$ integral bounds to accuracy $1/m$.

When old letters themselves enter the error we keep the old pools, allowing a common dilation and divisor for the old coordinates and an auxiliary cheap pool for new marks. We may require $\log(2+r)=s^{o(1)}$ for this auxiliary pool, since it starts at bounded radius and each fixed choice uses only bounded dilations and divisions. This leaves room for further matching marks, whose number has a fixed power saving. When using (15) impose also the smallness condition in its proof to accuracy $1/m$.

For tests of whether letters have expansions in given sets, first fix the target sets. Maximize the sum of the represented fractions for the finite list of tests by the same diagonal choice, and fix the representatives. Since later enlargements retain all earlier representations, a gain of positive limiting size in even one test would contradict maximality. Thus all but $o(s)$ answers remain unchanged simultaneously. When the targets change we maximize anew.

In a minimal alphabet all but $o(s)$ letters are isolated at every such enlargement. Indeed take a maximal matching of close pairs. If it has positive limiting size, replace one endpoint of each pair by the other. Otherwise every nonisolated vertex off the negligible set of endpoints can be replaced by an endpoint. In either case a positive proportion of nonisolated letters would contradict minimality.

To test multiplied differences divide the error by a common multiple of the multipliers. Division by any bounded positive integer is an automorphism for large $P$. Replacing every generator by its quotient and multiplying the radius by the divisor retains the original ball as well. In particular we can prepare the marks for (4) before testing isolation.

## 5. The graph of occupied pairs

We shall encode a cover by a graph in which every edge comes with a point of $A$. The useful restriction on this graph is that three sufficiently separated edges admit a second pairing of their ends. It leads to the two rectangles of (5) by looking at the neighbourhoods of just two vertices.

### An initial cover

We use the following finite estimate from the accompanying formalization, `TripleSums.rank_one_contraction`. It counts uncovered representatives, since one centre may carry many points of $A$.

*Contraction lemma.* Suppose $s$ is sufficiently large, $s\le\log P$, $A$ is admissible, $0\in V$, $A\subseteq R+B_r(F)$, $r\ge1$, and
$$
 |V|\le se^{25z},\qquad |F|\le se^{-15z},\qquad \log r\le e^{3.5z}.
$$
If $M=|R\setminus(V+V+B_r(F))|>s^{1.0005}$, one may replace $R$ by a list of at most $|A|$ representatives, retaining the cover, and enlarge $V,F,r$ so that the new $M$ is at most
$$
      (1-10^{-7}(\log s)^{-4})M .
$$
The increases in $|V|,|F|,\log r$ are at most $se^{20.5z},se^{-17z},e^{3z}$ respectively.

To see how two alphabets can arise, suppose that after fixing two input centres $x_2,x_3$ we have replacements $x_1+x_2+x_3\simeq u_1+u_2+u_3$ in which the three output lists have sizes at most $s^{1+\rho},s^{1+\rho},s^\rho$, respectively. Then
$$
                    x_1\simeq u_1+(u_2+u_3-x_2-x_3)
$$
covers these $x_1$ by two alphabets of sizes at most $s^{1+\rho}$ and $s^{1+2\rho}$. The difficulty is to obtain short lists on a sufficiently large family, allowing also for replacements involving already covered centres. For this we invoke the full contraction lemma.

Start with $R=A,V=\{0\},F=\varnothing,r=1$. Since initially $M\le s^2$, after $O((\log s)^5)$ steps the uncovered list $S=R\setminus(V+V+B_r(F))$ has size at most $s^{1.0005}$. The hypotheses persist throughout, since every fixed power of $\log s$ is $o(e^{z/2})$. Allowing one error for the point and one for its representative gives
$$
             A\subseteq ((V+V)\cup S)+B_{2r}(F).
$$
Absorb $S$ by §3. The new marks have a fixed power saving and the dilation is polynomial, so after renaming $r$ we have
$$
 A\subseteq V+V+B_r(F),\qquad |V|\le s^{1+1/50000},\quad
 |F|\le se^{-14z},\quad \log r\le e^{3.5z}.                    \tag{10}
$$

### Splitting short relations

A point may admit several pair descriptions. Fix one for each point. We want a relation between six input and six output letters to break up into pieces, each meeting only a few possible letters once one of its letters is specified. We use the splitting argument of Hou and Yang [7, Lemma 3.2 and the following identification step], with twelve occurrences in place of eight.

Consider all signed relations of length at most twelve in the alphabet whose sums lie in six times the cover error. Split off cancelling pairs first. Process the remaining signed multisets in decreasing order of support size, fixing at each size the family of pieces then present. Call a proper nonempty part eligible if it takes the full coefficients on its support and has $T$ extensions in this family with pairwise disjoint complementary supports. Put
$$
       d=\lceil s^\alpha\rceil,\qquad T=\lceil d^{11}(\log s)^2\rceil .
$$
With probability tending to one, a fresh sample at rate $1/d$ contains an entire complement for each eligible part simultaneously. Indeed every complement has size at most eleven, so for a given part the failure probability is at most $\exp(-T/d^{11})$. There are polynomially many parts, and by the union bound and Markov's inequality we can use $O(|V|/d)$ marks. Subtracting the marked complement from its extension puts the sum of the eligible part in the enlarged error. Subtracting that part from any extension does the same for its complement. Split each piece admitting a split at one such part and continue on smaller supports. There are only twelve levels, so this costs a bounded dilation.

Fix a signed letter and its coefficient in a final piece. At each proper partial support in enumerating such pieces there were fewer than $T$ disjoint complements, or the piece would have been split. The union of a maximal disjoint family meets every complement. We may therefore choose some next letter in at most $12T$ ways, allowing the order to depend on the extension. There are boundedly many coefficient choices and at most eleven further letters. Thus only $O(T^{11})$ letters can occur with any given one.

A piece $v-v'$ tells us that the two letters are close. Join all such pairs and take connected components. Set aside components larger than $d$ and those containing a letter that occurs alone with coefficient $\pm1$ in a piece. In each large component mark the centres of a maximal disjoint family of graph balls of radius $d$. Each ball has at least $d$ vertices and the doubled balls cover, so $O(|V|/d)$ marks suffice. Small components have diameter at most $d$. Following paths now puts every set-aside letter in the enlarged error and allows one representative for each remaining component, called a live class. All dilations so far are polynomial.

Join live classes occurring together in a piece. Say two classes conflict if their distance in this graph is at most two, including equality. Each class has at most $d$ letters, so the number of conflicts per class is bounded by
$$
                    \Delta=O(1+d^2T^{22}).
$$
Take $\alpha=.00003$ in (10) and $\alpha=.000001$ for a linear cover. Then $\Delta\le s^{.009}$ and $\Delta\le s^{.0004}$ respectively for large $s$. In both cases the number of marks has a fixed power saving. Make an ordinary edge for each pair of nonconflicting live classes assigned to at least one point. Its witness is such a point, within the enlarged error of the representative sum. The ordinary degree sum is at most $2s^2$.

Successively remove vertices of ordinary degree at most $10\Delta$. Each removed edge and each conflicting pair can be covered by one single centre, and a pair using a set-aside letter needs only its other letter as centre, or zero if both were set aside. This gives $O((1+\Delta)|V|)$ singles, hence $O(s^{1.01})$ in (10) and $O(s^{1.001})$ in the linear case. For the former use $d=\lceil s^{.015}\rceil$ in absorption, giving $O(s^{.995}\log^2 s)$ marks and $O(s^{.63})$ survivors. We defer absorption until the pattern is known.

### A restriction on neighbourhoods

On the remaining vertices let $N(v)$ consist of the ordinary neighbours of $v$ and all vertices in conflict with it. We use adjacency in this enlarged graph, so $v\in N(v)$.

*Pairing lemma for edges.* Three ordinary edges whose six ends are mutually nonconflicting admit a second perfect matching in the enlarged graph.

*Proof.* For each edge take all points assigned to its class pair. These three sets lie in translates of the enlarged error, so (3) gives a tuple unique in their product. Take another multiset for its sum. Writing all six points by their fixed original pairs gives a twelve-term relation with error at most six times the original error. We can therefore use the splitting just constructed.

No two inputs belong to the same piece, since their classes would conflict. An input cannot be alone, since unit singletons were set aside. Thus each input requires at least one output and there are just six outputs. Each piece containing an input is consequently a difference of two letters in the same class. The output pairs match the six classes, and each pair is an ordinary edge since its ends survived and do not conflict. If the old matching recurred, permuting the outputs would return them to the three assigned sets, contrary to uniqueness.

*Neighbourhood lemma.* For an independent triple $a,b,c$ of distinct vertices and $\delta=24\Delta$ we have
$$
 |N(a)\triangle N(b)|>\delta\quad\Longrightarrow\quad
 |N(c)\setminus(N(a)\cup N(b))|\le\delta .                    \tag{11}
$$

*Proof.* Suppose both differences exceed $\delta$. Interchange $a,b$ if necessary so that $|N(a)\setminus N(b)|>12\Delta$. Choose an ordinary partner of $a$ there, one of $c$ outside $N(a)\cup N(b)$, then any ordinary partner of $b$, avoiding conflicts with the three vertices and earlier choices. The candidate sets before exclusions have sizes greater than $12\Delta,24\Delta,10\Delta$ respectively, and we need avoid at most five conflict neighbourhoods at each step. In a second matching the independent triple must take the three partners bijectively. The partner chosen for $c$ can take only $c$, after which the partner chosen for $a$ can take only $a$. This contradicts the pairing lemma.

### Two pivots

We use (11) to put all but a sparse set of edges into (5). A pivot is a vertex whose neighbourhood we take as a core. Take a first pivot $a$ of minimum degree and put $W=N(a)$. The first wing $I$ consists of the outside vertices with $|N(v)\triangle W|\le\delta$. Write $R$ for the remainder. For distinct nonadjacent $u,v\in R$, apply (11) to $(a,v,u)$ and $(a,u,v)$. Since $R$ misses $N(a)$, each one-sided difference of their neighbourhoods within $R$ has size at most $\delta$.

Take a second pivot $b$ of minimum internal degree in $R$ and put $K=N(b)\cap R$, $J=R\setminus K$, with empty parts for an empty remainder. Each vertex of the second wing $J$ is nonadjacent to $b$ and therefore misses at most $\delta$ members of $K$ and has at most $\delta$ neighbours in $J$. The analogous bounds for $I$ follow from its definition. Thus in each rectangle $W,I$ and $K,J$ every wing vertex misses only $O(\delta)$ ordinary partners in its core, even allowing for conflicts.

Edges from $I$ outside $W$ and edges internal to $J$ number $O(\delta |V|)$ in total. Treat them as additional singles. Absorption gives (5) up to error, placing zero in $W$ and permitting its incident pairs, a change of at most one vertex. We keep the original graph. Only ordinary edges supply witnesses, though the output of an exit may use any permitted pair.

For a linear alphabet write $w,i,k,j$ for the limiting sizes of $W,I,K,J$ respectively, $x=w+k$ and $n=x+i+j$. The two minimum degrees give
$$
 w^2+k^2+wi+kj\le2,\qquad 2wi+k(k+j)\le2,\qquad
 wi+\max(w,k)j\le1.                                            \tag{12}
$$
For the first inequality sum the global lower bound on $W\cup I$ and the internal lower bound on $K\cup J$. For the second count the first rectangle in both directions and add the internal degrees in $R$. For the third sum degrees on $I\cup J$. Only $O(\delta|V|)$ internal edges are counted twice, so even with conflicts the sum is at most $s^2+o(s^2)$. Each vertex of $J$ has both lower bounds. In particular $x\le2$ by $w^2+k^2\le2$. We shall also use the construction in induced graphs. Restricting neighbourhoods can only decrease the two differences in (11), so the implication persists.

## 6. Counting after a projection

We want to count the second rectangle without paying for the whole first wing. To do so we put $W$ into the error, an operation we call projection. The pairs $W+V$ become singles, which we absorb. We shall see that in the remaining rectangle it suffices to count the core and at most as many further letters as there are in the smaller part.

After absorption the cover has the form
$$
                    A\subseteq U+(U\cup T)+B,                 \tag{13}
$$
initially with $U=K\cup\{0\}$ and $T=J\setminus U$. This is (5) with first core $\{0\}$ and empty first wing. For a linear alphabet use the fixed-round convention of §3 whenever the original error together with the signed letters of $W$ has cost at most $c<\lambda$. If the projection error is cheap take $c=0$.

Choose a subset $U$ of the original core, containing zero, to which every core letter can be moved within the allowed error. Minimize its limiting size $p$ as in §4. Keeping $U$ fixed, minimize the limiting size $t$ of a subset $T$ of the original wing needed to represent its letters, using $U$ first. Thus $p\le k$, $t\le j$. Enlarge $B$ to cover both displacements on each original edge. We use the old pools with a common dilation and divisor and the extra cheap pool of §4. For (15) fix the old rules and their rank defect before these choices.

The isolation argument applies within each part. Across the parts a close wing letter may be dropped, and two core letters close to the same wing letter can themselves be merged at twice the radius. Keep zero and any exceptional letters as roots.

Call a rectangle *full* if all but $o(s^2)$ of its pairs occur. When $p,t>0$ a full rectangle stays full by restriction to the retained subsets, with the original points as witnesses. By averaging, all but $o(s)$ vertices on either side miss only $o(s)$ partners. In every test below we take fibres at the cover radius $B$ in (13), before enlarging the error for matching.

### Counting one rectangle

If $p=0$, put $U$ into the error at cost zero. Then (13) contradicts (6) with $T\cup U$ as singles. We treat the case of two positive parts first.

*Rectangle lemma.* If $p,t>0$ and the rectangle is full, we can cover $A$ as in (6) with additional cost over $c$ at most
$$
                         (p+\min(p,t))\log3.                  \tag{14}
$$

*Proof.* Here and in subsequent tests on linear alphabets take $d=\lceil s^{.00001}\rceil$ in (4), preparing up to four successive cancellations. We need only $o(s)$ marks at bounded radius and can omit $o(s)$ atypical or nonisolated letters from the choices.

At a typical nonzero $v$ take three neighbours $y_1,y_2,y_3$ in the opposite part. Use the three occupied pairs $(v,y_i)$ in an exit and cancel the neighbours. A miss leaves at most two slots for $3v$, giving a changed rule on padding with zero. With three matches, a residual of three $v$'s would force the old pairs unless two copies of $v$ were paired together and two neighbours paired together. One of these pairs is forbidden since one part is $T$. Thus we have ternary rules on both parts except at $o(s)$ roots. Counting the entire alphabet by (7) costs $(p+t)\log3$ in addition to $c$. This suffices when $t\le p$.

To obtain the other bound, $2p\log3$, we count just the core slot of (13). With $U$ fixed maximize membership of $T$ in $2U$ and $3U$ simultaneously. Include the errors of the discarded blocks in (4), obtained by subtracting successive residual equalities. Repeat the test at $a\in U$ with three neighbours in $T$. We ask when a wing letter can remain in the residual for $3a$.

There are at most three wing slots in the output. Three matches use them all. With two matches and a wing letter left, the missed neighbour uses only core slots, two if the residual is a pair and three if it is a singleton. With one match and a nonempty residual, both misses have size two and the residual is a singleton. If it belongs to the wing, at most one wing slot is available between the two misses, so at least one miss consists entirely of core letters. With no matches the residual is empty.

If a positive set of wing letters lies outside $3U$ up to error, take the neighbours there. The preceding count forces the residual to lie entirely in $U$. Otherwise almost every wing letter has an expansion of length $l=3$ on $U$. If a positive set still lies outside $2U$, choose the neighbours there. A wing letter can then survive only as a singleton, so its expansion fits in three slots. In the remaining case use $l=2$, since a wing letter can survive together with one core letter. Fix one expansion per wing letter, keeping the $o(s)$ exceptions as additional roots, and pad with zero as necessary.

A substitution may undo the change in a rule at a nonzero $a$. If it leaves three copies of $a$, some wing letter $v$ has expanded entirely to $a$, so $v\simeq la$. With $l$ fixed, isolation for multiplied differences makes the assignment $a\mapsto v$ injective. Make $a$ a root if $v$ is exceptional for isolation or for the ternary test. Otherwise use the rule at $v$ itself to write
$$
              3la\simeq 3v\simeq v_1+v_2+v_3 .
$$
Expand each $v_j$ to length $l$, padding a retained letter with zeros. If all $3l$ slots were $a$, each $v_j$ would be close to $la$ and hence equal to $v$ by isolation. This contradicts the change at $v$.

Thus at most $\min(p,t)s+o(s)$ core letters need radix $3l$ in place of three. Use ten in place of six in the potential of the digit lemma, since $3l\le9$. The additional cost is at most $p\log3+\min(p,t)\log3$, with the old error charged once. This pays for the core slot in (13), leaving the other slot as one of $O(s)$ singles in (6).

*Loop lemma.* Suppose $t=0$ and almost every retained core letter has linearly many occupied neighbours among the representatives. Then the additional cost is at most $p\log5$.

*Proof.* Put $T$ among the roots. In the three-neighbour test an unchanged residual now forces a loop at $a$, since a return to the original pairs is impossible. Even if found on the output side the loop is occupied at radius $B$. Whenever the test has not already given a ternary rule, use
$$
                          (a,a),\ (a,a),\ (a,y).
$$
A miss at $y$ leaves at most four slots for $5a$. A match cannot leave five copies of $a$, since these force the original pairs. The digit lemma gives the bound.

In particular the hypothesis holds when $R=K\cup J$ had minimum internal degree $ks+o(s)$ and $p>j$. A retained $K$ vertex loses at most $js+o(s)$ neighbours in $J$ and $(k-p)s+o(s)$ in $K$, leaving at least $(p-j)s-o(s)$ apart from negligible conflicts.

### A bound independent of the degrees

*Projection lemma.* We have
$$
                    \log P/s\le c+(p+t)\log6+o(1)              \tag{15}
$$
when $B$ is cheap, or when $W$ has rules of common radix $b$ with cheap error and $c=w\log b$.

*Proof.* The cheap case is (9). In the other case a triple equality may involve many letters of $W$ through the projection error. We use the old rules to ensure that very few such columns have to be estimated on triple rows.

Take independent old rules on $W$ first in the determinant argument, numbering at least $|W|-e$ with $e=o(s)$. Use separate coordinates for $W$ and the new letters. Each new cover error consists of at most $M$ signed old letters, dilated old errors and fresh cheap errors. In the slow choices require $(e+\sum_\nu |D_\nu|)\log(2+M)=o(s)$ for the old generators. This holds for fixed choices and hence along a diagonal. Before lifting the system divide all old coordinates, letters and generators alike, by the same invertible integer. This leaves the old rows unchanged. Increase $M$ to accommodate undivided terms. Fresh errors may likewise be divided within their own pools.

Expand at the error columns as in (8). The old rows are zero on fresh error columns, so in any nonzero term at most $\sum_\nu |D_\nu|$ old rows have been used. Expand next at the surviving old rows, supported on $W$. The simplex estimate gives at most $b^{|W|}$ per minor. At most $e+\sum_\nu |D_\nu|$ old letter columns remain, so the number of choices is $\exp(o(s))$.

Restricted to these remaining columns each triple row has norm $O(1+M)$. Expanding there costs another $\exp(o(s))$ by the same binomial estimate and Hadamard's inequality with the stated smallness condition. The remaining triple rows on the new letters cost at most $6^{|U|+|T|}$, proving (15). Fixed dilations, bounded division and further matching marks in the fresh pool preserve the conditions used in the minimizations.

## 7. Proof of the cover theorem

We prove Theorem 2 by showing that a wing too large for a linear cover would give a unique triple. After projecting away its core we are left with a smaller alphabet on which the digit count must be tight. Equality will force almost every doubled letter to carry a single point. Two copies of a suitably chosen such point, together with a point from the large wing, will give the contradiction.

### The two scales of the cover

Suppose Theorem 2 fails. Choose the $m$th counterexample with $P$ increasing to infinity and with no cover (1) for $C=m$. Thus every fixed $C$ eventually fails. By (10) and §5 we have a cover, which we call the fine cover,
$$
 A\subseteq ((W+H)\cup(K+(K\cup J)))+E,\quad
 H=W\cup I\cup K\cup J,\quad E=B_r(F),
$$
where $|H|\le s^{1.00002}+1$, $|F|\le se^{-13z}$ and $\log(2+r)\le e^{3.6z}$. Indeed the added marks have a fixed power saving and the dilations are polynomial. Let $d_1,d_2$ be the two successive minimum degrees in §5, using zero for empty graphs. Summing ordinary degrees, with at most $\Delta$ conflicts per vertex and allowing for the move of zero, gives
$$
 |W|\le d_1+1,\quad |K|\le d_2,\quad
 |H|\,(d_1-\Delta)\le 2s^2+O(d_1+1),\quad
 |R|\,(d_2-\Delta)\le 2s^2+O(d_2+1).
$$
Here $R=K\cup J$ up to the move of zero. We must have $d_1=o(s)$, since a positive lower bound on $d_1/s$ along a subsequence would already make the cover linear.

The first projection must keep its error cheap even if $d_1/s$ tends to zero very slowly. Put $a=\max(d_1/s,s^{-.01})$. Then $|H|=O(s/a)$, by the bound on $|H|$ itself when $a=s^{-.01}$ and by the first degree inequality otherwise. Move $W$ into the error and absorb the singles $H$ into the pattern on $K\cup\{0\},J$, stopping at $\lceil as\rceil$ survivors. The ratio of the initial to the final list size is $O(1/a^2)$, so the dilation is polynomial in $1/a$. The new marks have a fixed power saving. The $O(as)$ letters of $W$ contribute only $O(as\log(2/a))=o(s)$ to the cheapness sum. Add the survivors last.

If also $d_2=o(s)$ on a subsequence, put $b=\max(a,d_2/s)$. Then $|R|=O(s/b)$ by $R\subseteq H$ if $b=a$ and by the second degree inequality otherwise. Moving $K$ into the error leaves these letters as singles. Absorb down to $\lceil bs\rceil$ with pattern $\{0\}$. The further dilation is polynomial in $1/b$, and $b\log(2/b)\to0$. Thus (2) gives (3) throughout, and at the end $A$ lies in one translate, a contradiction.

It follows that $d_2/s$ is bounded away from zero. Hence $V=W\cup K\cup J$ has size $O(s)$, while $|I|/s\to\infty$ since otherwise the fine cover would be linear on a subsequence. Passing to limits gives
$$
                k>0,\qquad k(k+j)\le2.                        \tag{16}
$$
If $d_1\le se^{-u/2}$ we could even put $W$ in the second error of (1) and absorb all singles into $V+V$ with polynomial dilation. The old error fits the first allowance. For the second, $se^{-u/2}+O(s^{1-\beta})=o(se^{-u/4})$ for any fixed $\beta>0$, and the added logarithmic radius is $O(\log s)$. Hence $d_1>se^{-u/2}$ eventually. We retain both the fine cover on $H$ and the cheap projected cover on $K,J$.

### Choosing a point after the shifts

The point from the large wing will have to pass several matching tests whose shifts depend on a loop chosen later. We can prepare the marks now. Use two matching steps on $H$ with $d=\lceil s^{.0002}\rceil$ and shifts formed from at most twenty signed letters or points of $A$. Let $E'\supseteq E$ accommodate the errors and their sums in these steps. There are at most $s^{.99991}$ extra marks and fewer than $s^{.009}$ exceptional translates per shift and length, since $1.00002-.0002<.99991$ and $42\cdot.0002<.009$.

*Choice lemma.* For any list of at most five shifts $g$ of length at most nineteen we can choose
$$
           t_0=i+w+e\in A,\quad i\in I,\quad w\in W,\quad e\in E,
           \qquad i\notin V+E',                               \tag{17}
$$
so that the first test works for $i$ at every $g+w$ and the second for $w$ at every $g$.

*Proof.* If no such choice is possible, points with $i\in V+E'$ are covered by $V+V+E'+E$, as are points already described by two letters of $V$. For an exceptional $w$ use the centre of its exceptional translate plus $i$ as a single. For an exceptional $i$ at a fixed $w$ use its translate centre plus $w$. Over the bounded list of shifts and lengths these cost $O(s^{.009}|I|)$ and $O(s^{.009}|W|)$ singles respectively. Their total is $O(s^{1.01})$, so absorption into $V+V$ as in §5 with $d=\lceil s^{.015}\rceil$ gives (1), a contradiction.

### What equality forces

Include $E'+W$ and its negative in the cheap projected error. Minimize as in §6 to obtain the coarse cover (13), keeping these sets in $B$. Write $Y=U\cup T$. Each fine letter of $V$ is within $B$ of a chosen letter of $Y$, using zero for $W$. We have $p>0$ by §6. If $t>0$ the rectangle lemma contradicts (6), since $2\log3<\lambda$ and
$$
 p+\min(p,t)\le2
$$
by $p\le k$ when $k\le1$ and $p+t\le k+j\le2/k$ otherwise. Thus $t=0$. By (15), $p\ge\lambda/\log6>1.26$, so $j\le2/k-k<.33$. In particular $p>j$. The loop lemma, the cost obstruction and (16) give
$$
              \lambda\le p\log5\le k\log5\le\sqrt2\log5.
$$
Hence $p=k=\sqrt2$ and $j=0$. Almost every retained letter has an occupied loop, since a positive fraction without loops would give ternary rules and a strict saving in (7). The retained degree estimate of §6 now leaves only $o(s^2)$ unoccupied pairs.

*Rigidity of the digits.* Let $L$ consist of $o(s)$ exceptional letters including the roots, and let $Q$ be any cheap sum of balls. Among all relations
$$
 \sum_{v\in Y} c_v v\in Q,\qquad
 \sum |c_v|\le20,\qquad |c_v|\le4\quad(v\notin L),\qquad c_v\in\mathbb Z .
 \tag{18}
$$
only $o(s)$ letters outside $L$ occur with nonzero coefficient.

*Proof.* Enlarge all digit ranges to $0,\ldots,4$, putting the digits on $L$ in the root error. Suppose $m$ relations have disjoint nonempty supports off $L$. On each such support both the positive and the negative parts of the coefficient vector are legal digit patterns. Replace the positive pattern whenever it occurs by the negative one. The two are distinct, and disjointness ensures that a later replacement cannot restore an earlier pattern. Each change costs one $Q$ and at most twenty signed exceptional terms. On each support we have excluded at least one pattern out of at most $5^{20}$, leaving at most
$$
                         5^{|Y|}(1-5^{-20})^m .
$$
The total error still has logarithmic size $o(s)$ at every fixed linear radius of the digit count. A linear $m$ would therefore save a fixed amount in (7), contradicting (6) since $A\subseteq Y+Y+B$. Hence a maximal disjoint family has size $o(s)$.

Adjoin its supports to $L$ and repeat with the same original relations, measuring disjointness off the enlarged $L$. Maximality ensures that every surviving support loses at least one letter at each step. The argument still applies since we have added only $o(s)$ letters. After twenty steps no support remains.

### The diagonal

*Singleton lemma.* For all but $o(s)$ letters $a\in Y$, the fibre $L_a=A\cap(2a+B)$ consists of one point.

*Proof.* Apply (18) with a sufficiently large fixed multiple of $B$ and call the letters left after removing the exceptional letters good. Distinct unordered pairs of good letters have disjoint fibres, since an intersection would give a relation with coefficients of absolute value at most two. All but $o(s^2)$ off-diagonal pairs are occupied, and only $o(s^2)$ touch exceptional letters. As $|Y|=(\sqrt2+o(1))s$, this gives $(1+o(1))s^2$ disjoint nonempty fibres for $s^2$ points. All but $o(s^2)$ are singletons. This count alone could leave every diagonal fibre multiple.

To compare a loop with three singleton fibres choose distinct good letters $a,y,z'$ and exclude the possibility
$$
                  4a+y+z'-5b-c\in6B,\qquad b,c\in Y.          \tag{19}
$$
For fixed $b,c$ the multiset of the first six letters is determined, since subtracting two choices gives (18) with coefficients of absolute value at most four. Thus (19) excludes only $O(s^2)$ ordered triples. A bad off-diagonal pair spoils at most $O(s)$ triples, so in all only $o(s^3)$ triples are lost. For almost every $a$ with occupied loop we can therefore choose $y,z'$ avoiding (19) such that the fibres at $a+y,a+z',y+z'$ are singletons, say $c_1,c_2,t_1$.

For any $\ell\in L_a$ take another representation of $2\ell+t_1$. Its six letters cannot include five equal ones by (19). The differences of input and output multiplicities therefore have absolute value at most four. By (18) the output contains four copies of $a$ and one each of $y,z'$, accounting for all six slots. According as $y,z'$ are paired together or apart, the new representation uses two loop points and $t_1$, or one loop point and $c_1,c_2$.

To compare the offsets in the fibre we use an injective rational function $f$ on $B$ preserving equalities of triple sums, which we call a score. Choose integral words for the elements of $B$ in its generators and take the rational span of the rows recording such equalities. If a difference of words for distinct elements lay in the span, a nonzero minor would kill their group difference. By the error-column estimate of §4 its absolute determinant is $\exp(o(s))<P$. Hence a generic functional annihilating the span gives the desired score.

Let $M,m_0$ be the maximum and minimum scores on $L_a-2a$. At a maximizing $\ell$ the first alternative cannot change the multiset. Indeed after cancelling the centres, both new loop offsets must also attain $M$, and $f$ is injective. In the mixed case with new loop point $\ell'$ the centres again cancel, leaving an equality of triples in $B$. Hence
$$
  2f(\ell-2a)=f(\ell'-2a)+f(c_1-a-y)+f(c_2-a-z')-f(t_1-y-z').
$$
Since $f(\ell'-2a)\le M$, we obtain
$$
          f(c_1-a-y)+f(c_2-a-z')-f(t_1-y-z')\ge M.
$$
At a minimizing $\ell$ the same argument bounds the very same quantity above by $m_0$. Thus $M=m_0$, proving the lemma.

### Returning to the fine cover

It remains to choose a loop point $\ell$ for which the choice lemma will force uniqueness of $\{\ell,\ell,t_0\}$. The obstruction to applying (18) is a letter occurring five times. We first show that for a suitable loop only three such letters need be considered.

Put zero, the roots and every exception to the singleton lemma into $L$. Write $\ell_b$ for the unique loop point at $b\notin L$. Apply (18) afresh with this $L$ and $Q=10^4B$, and remove from $Y\setminus L$ the additional exceptional letters to form $Z$. For each $b\in Y$ at most three $a\in Z$ satisfy
$$
                     4a-5b-c_a\in10^3 B,\qquad c_a\in Y.      \tag{20}
$$
Indeed choose one $c_a$ for each such $a$. For distinct choices $a,a'$, subtracting their relations gives coefficients of absolute value at most four unless $c_a=a'$ or $c_{a'}=a$. If neither equality holds, the coefficient of $a$ is nonzero, contrary to (18). Thus the arrows $a\mapsto c_a$ cover every unordered pair of choices, giving $\binom m2\le m$ for $m$ choices. Since $3|Y|<4|Z|$, some $a\in Z$ has at most three possible $b$'s. Keep those outside $L$ different from $a$. Each needs a singleton loop but need not belong to $Z$. Put $\ell=\ell_a$ and use (17) for the at most five shifts
$$
                      2\ell,\quad \ell,\quad 2\ell-2\ell_b
                      \quad(b\text{ retained}).
$$

Fix both descriptions of each point throughout the argument. Each fine slot in $V$ becomes one coarse letter up to $B$. A slot outside $V$ is paired with a member of $W$, so subtracting its partner and the fine error from its point replaces the slot by the two coarse letters of that point up to $2B$. Two such slots belong to different output positions, even if the points coincide. If one expands to $b,b$ with $b\notin L$, its point is $\ell_b$ because the fixed coarse description uses the original radius $B$.

Consider any representation of $2\ell+t_0$. Test $i$ against the six fine slots at shift $2\ell+w$. A match is outside $V$ by (17). Its partner and the partner of $i$ lie in $W$, so its point is within $4B$ of $t_0$. The other two points give four coarse letters summing to $4a$ up to $10^3B$. By (18) all four are $a$, and both points equal $\ell$.

On a miss at most four fine slots remain for $2\ell+w$. Testing $w$ leaves at most three for $2\ell$, expanding to at most six coarse letters for $4a$. Unless some $b\notin L$ different from $a$ occurs at least five times, (18) forces exactly four copies of $a$, since even six copies give net coefficient $-2$. Four copies in at most three slots force one slot to expand to $a,a$. Its point is $\ell$.

In the exceptional case $b$ satisfies (20), padding by zero if necessary. Five copies in three slots require two doubles, hence two points $\ell_b$. The last point is $t_0+2\ell-2\ell_b$. Test $i$ against its two slots at shift $2\ell-2\ell_b+w$. A match puts this point within $4B$ of $t_0$. A miss leaves no slot for the shift, giving $2\ell-2\ell_b+w\simeq0$. Since $W\subseteq B$, either way $4a-4b\in10^3B$, contrary to (18).

We have found one copy of $\ell$. Cancel it and test $i$ at shift $\ell+w$ in the remaining representation of $\ell+t_0$. A match leaves the other point over $a,a$ by (18). A miss followed by testing $w$ leaves at most one fine slot for $\ell$. By (18) it must expand to two $a$'s, so again its point is $\ell$. The remaining point must equal $t_0$. Thus $\{\ell,\ell,t_0\}$ is unique for its sum, contradicting admissibility and proving Theorem 2.

## 8. The size of a minimal linear alphabet

We begin the proof of Theorem 3 by showing that a counterexample must use more than $2.07s$ letters even in a minimal cover. The digit count gives this at once if almost every letter admits a ternary rule. The point is that letters requiring five digits would have to occur in so many occupied pairs that the degree sum gives a compensating bound.

Suppose henceforth that (1) holds and
$$
                         \log P\ge(\lambda+\eta)s              \tag{21}
$$
for a fixed $\eta>0$. Minimize $n=\lim |V|/s$ among linear covers, allowing a factor $1+o(1)$ on each of the four error allowances in (1). Polynomial dilation and bounded division preserve this class, as does adding $O(s^{1-\beta})$ marks to the second pool at polynomial radius for any fixed $\beta>0$. We use the conventions of §4 with these restrictions. An arbitrary $o(s)$ additional marks at bounded radius would preserve cheapness but could exceed (1), so here we require a fixed power saving. We may include zero throughout.

### The graph of all occupied pairs

*Alphabet lemma.* Under (21) the minimum satisfies
$$
                                  n>2.07.                     \tag{22}
$$

*Proof.* For this lemma only, join two letters whenever their pair is occupied at the original cover radius. We must be able to use neighbours of a typical letter even when all of them are among the exceptions to isolation.

Prepare (4) for four cancellations. We also need a variant for $g+2y$ against five slots. Except for $O(d^{42})$ translates in the doubled variable, a sublist represents $2y$ up to error and the rest represents $g$. Indeed a fully marked support again makes the residual shift small, since two copies of a marked $y$ cost only twice the radius. The free slots then represent $2y$ and the fixed slots represent $g$. A hit on $y$ or a row with no free slots excludes a translate for $2y$, so we require separation of the doubled candidates. With $d=\lceil s^{.00001}\rceil$ every exceptional count is $o(s^{.0005})$.

Take a sufficiently large fixed multiple $D$ of the final test error and group letters into connected components by joining letters whose difference lies in $D$. Differences within a component lie in $|V|D$. By minimality all but $o(s)$ letters form singleton components. Omit also letters failing the required divided separation.

Almost every remaining letter has neighbours in at least $s^{.001}$ components. Otherwise delete the deficient letters, retaining zero. For each deleted $a$ and each component containing a partner choose one representative $y_0$ of the component. The single centre $a+y_0$ covers every corresponding pair after adding $|V|D$ to the error. This costs at most $s^{.001}$ centres per deleted letter, hence $O(s^{1.001})$ in all. Absorption into the remaining square contradicts minimality. Call the remaining nonzero letters regular.

To use a whole component as one choice of neighbour, put, for regular $a$ and each component $C$ meeting its neighbourhood,
$$
          U_{a,C}=\bigcup_{y\in C}\bigl(A\cap(a+y+E)\bigr),
$$
where $E$ is the original error in (1). Fix $y_C\in C$ and choose a point of $U_{a,C}$ maximizing a score on offsets from $a+y_C$. Use one common score as in §7 on the polynomially dilated error, which is cheap by (1). If another representation of a triple of chosen points returned to the same three unions, permute it into their order. The three fixed centres cancel. Equality of the sums of the scores then forces equality at each maximum, hence equality of points. Thus admissibility gives an exit from the unions, even for triples involving different centres.

Record an actual partner $y$ for each chosen point, so that (4) starts at the original error. A match for $y$ returns to its component. Distinct components provide separated choices, so the exceptional translates cannot exhaust the available components. For a regular partner, including a loop at a regular letter, the component is a singleton.

The degree sum on regular letters is at most $2s^2+o(s^2)$. Indeed for fixed $a$ test $a+y\simeq c+d'$ whenever the two pairs represent the same point. A miss puts $a$ near zero, and a match forces the original pair by isolation of $y$ and then of $a$. Thus apart from $o(s^{.0005})$ exceptional choices of $y$ per $a$, each unordered pair has a witness belonging to no other pair.

Let $B$ consist of regular letters with no ternary rule on $V$ at the enlarged test error. By the three-neighbour test each $b\in B$ has a loop, and testing two loops and a neighbour gives a quinary rule. The argument of §6 applies because a return to the three original unions is excluded. If $|B|=o(s)$, (7) and (21) give $n\log3\ge\lambda+\eta$, proving (22).

### Letters without ternary rules

Suppose $|B|/s$ has positive limit. We claim that almost every $b\in B$ sees almost every regular letter. Fix $b$. First we show that all but $o(s)$ other $c\in B$ are adjacent to $b$. Use the triple
$$
                     (b,b),\quad (b,y),\quad (c,c).
$$
Choose $c$ avoiding the exceptions of the doubled test at shift $3b$, then choose the partner $y$. Cancel $y$ first and split the remaining slots between $2c$ and $3b$ by the doubled test.

Three or more slots for $2c$ would leave at most two for $3b$, impossible. Fewer than two, padded by zero, would give a binary rule at $c$, hence a ternary one on adjoining $c$. For the same reason the two slots must both be $c$. The remaining block has at most three slots and must consist of three $b$'s, since otherwise padding gives a ternary rule at $b$. Thus the cancellation of $y$ was a match. Without the edge $b,c$ the two $c$'s must pair together, forcing a return to the original unions.

Let $S$ be the regular nonneighbours of $b$. We next show that $S$ spans $o(s^2)$ edges. Otherwise take $(b,b),(b,y),(v,w)$ with $v,w\in S$ and cancel $y,v,w$. Choose the ends of the edge in reverse order, losing only $o(s^2)$ edges to the exceptional translates, then choose the component partner $y$. The residual must be three $b$'s, so every cancellation matched. Neither $v$ nor $w$ can take a $b$, forcing the old unions to recur.

If $S$ had positive limiting size, take $c\in B\cap N(b)$, $v\in S$ and an actual component partner $y$ of $v$. Test $(b,b),(b,c),(v,y)$, cancelling $y,v,c$ in this order. For all but $o(s^2)$ choices of $c,v$ we can choose $y$, by the exception bounds. Again three $b$'s remain. Since $v$ cannot take $b$, and pairing it with the match of $y$ returns the original unions, it must take $c$.

Thus all but $o(s^2)$ pairs between $B\cap N(b)$ and $S$ are edges. The first set has positive limiting size by the first test, so choose $c$ there seeing almost all of $S$. Sparsity inside $S$ leaves all but $o(s^3)$ triples of distinct vertices independent. Choose such a triple among the neighbours of $c$ passing the matching tests. Three unchanged copies of $c$ would have to pair with the three neighbours and reproduce the original unions. This forces a ternary rule at $c$, a contradiction.

Write $b_0=\lim |B|/s$ and $t=n-b_0$. Among the other regular letters there are only $o(s^3)$ independent triples. Indeed a typical $b\in B$ sees almost all of these letters and the same three-neighbour argument excludes every independent triple passing the tests.

For $t>0$ apply the following count to the loopless complement on the other regular letters. In a graph on $m$ vertices with $e$ edges, the ends of an edge $uv$ have at least $\deg u+\deg v-m$ common neighbours. Summing over edges and using Cauchy–Schwarz gives at least $(4e^2/m-me)/3$ triangles. Since our complement has $o(s^3)$ triangles, $e\le m^2/4+o(s^2)$. The original graph therefore contributes at least $(t^2/2-o(1))s^2$ ordered incidences there, also valid for $t=0$. Including incidences at $B$ gives
$$
                   b_0^2+2b_0t+t^2/2\le2.
$$
For $\alpha=\log3/\log5$ we have $\alpha<1$ and $\alpha^2<1/2$, so $(b_0+\alpha t)^2\le b_0^2+2b_0t+t^2/2$. Hence $b_0\log5+t\log3\le\lambda$, contradicting (7) and (21). This proves (22).

### The graph used in the rest of the proof

Return to the assigned graph of §5. Its surviving alphabet has size $ns+o(s)$ by minimality and absorption, so the isolation conclusion still holds. We keep this graph throughout §§9–11. Neighbourhoods include conflicts, each vertex being in conflict with itself, and only ordinary edges have assigned witnesses. In particular
$$
                     \sum_{v\in V}|N(v)|\le2s^2+\Delta|V|.
$$
For both rectangles and cliques, fullness means that all but $o(s^2)$ pairs occur in this graph and hence all but $o(s^2)$ are ordinary. Minimum degrees refer to this graph or the indicated induced subgraph.

Each time we repartition the vertices we start again with the assigned descriptions, retaining errors already used for membership tests. We bound the ordinary edges outside the proposed pattern by $O(s^{1.001})$ and absorb their centres together with the original exceptional centres. This permits every pair in the pattern as an output of an exit while leaving the graph unchanged.

We may put $o(s)$ exceptional vertices in the first core as roots, permitting all incident pairs. When we instead mark a vertex in the error we remove it from the choice of witnesses. Each incident pair is covered by its other endpoint as a single, or by zero if both ends are marked. An adjoined zero is used only as a cover letter. If already present we move it to the first core, changing at most one vertex in the counts.

Finally $w>0$. Otherwise project at zero cost as in §6. The argument following (16) gives either a contradiction or $p=k=\sqrt2$ with cost $\lambda$, also impossible under (21). Thus the global minimum degree is a positive multiple of $s$.

## 9. Two rectangles

Two full rectangles give binary rules on almost the entire alphabet. These rules force the alphabet to be large, but a large wing could still have a very small core. We shall use the positions of the letters in the output pairs to bound the price of eliminating a wing. This first gives a lower bound on the combined size of the cores for any two rectangles, then rules out the two rectangles from the original pivots.

Consider a repartition of the assigned graph into four positive parts with full rectangles $W,I$ and $K,J$, and $O(s^{1.001})$ ordinary edges outside (5). Write $X=W\cup K$, $Y=I\cup J$, $R=K\cup J$.

### The four binary tests

*Binary lemma.* For all but $o(s)$ letters in each part there is a binary rule. The following array gives the three input pairs and, when two slots remain after cancellation, the parts containing those slots. Lower-case entries belong to the corresponding upper-case parts.
$$
\begin{array}{c|ccc|c}
 &\text{first pair}&\text{second pair}&\text{third pair}&
      \text{residual if of length two}\\ \hline
 a\in W &(a,i_1)&(a,i_2)&(k',j')&W,W\\
 b\in K &(b,j_1)&(b,j_2)&(w',i')&X,X\\
 i\in I &(w_1,i)&(w_2,i)&(k',j')&V,V\\
 j\in J &(k_1,j)&(k_2,j)&(w',i')&V,V
\end{array}                                                     \tag{23}
$$

*Proof.* Fix the row label and vary the four other letters. Choose the third pair first, then the other neighbours, cancelling in reverse order. Fullness supplies the choices for all but $o(s)$ fixed letters. We may take all the chosen variables isolated and the fixed letter nonzero. Every miss consumes at least two slots, so even one miss leaves at most one slot for the doubled letter. Padding with zero then gives a changed rule.

With four matches the two $I$ entries in the first row require two $W$ partners. In the second row all three wing entries need core partners. This proves the restrictions in the last column. If the residual is unchanged in the first row, the two $I$ entries take the two copies of $a$. In the second row two copies of $b$ force $i'$ to take $w'$. In the third row two copies of $i$ must take the two $W$ entries. In the fourth $i'$ must take $w'$ and two copies of $j$ cannot pair together. In every case the old pairs recur, contrary to the exit.

We shall also need the following consequence of the first two rows. If a singleton residual lies in $Y$, some missed wing letter is a sum of two core letters up to error. Indeed the four cancellations used five slots, so there was exactly one miss, of size two. Missing a core letter would leave four wing letters in three pairs. Hence the two matched wing letters and the residual fill all wing places. Both discarded slots in the miss belong to the core, and their sum represents the missed letter by subtraction of consecutive residual equalities. We include this last error when testing membership in $2X$.

Applying (8) with all prices one gives
$$
                             n>3.28,                           \tag{24}
$$
since $3.28\log2<\lambda$. Counting edges alone cannot bound $n$ from above. Two disjoint rectangles of side lengths $Ls$ and $s/(2L)$ use $s^2$ edges between them and can have arbitrarily large total width. We therefore seek rules on a smaller alphabet.

Fix $X$ and maximize membership of both wings in $2X$ as in §4 before the matching tests. If each wing has a positive set outside $2X$ up to error, choose all wing variables in the first two rows from these sets. The singleton observation and the last column of (23) then give rules on $X$ alone. Since every permitted pair has an end in $X$, we can leave the other end as a single in (6). For $x\le2$ the cost $x\log2$ gives a contradiction.

### A ternary test and its cost

*Ternary lemma.* Almost every letter of $W$ has a ternary rule with all outputs in $W$ if a positive part of $I$ lies outside
$$
                         2W+(W\cup R)                         \tag{25}
$$
up to error.

*Proof.* Test three such neighbours at $a\in W$. Give $W,R,I$ weights zero, one and two respectively. Each permitted output pair weighs at most two. If the residual is nonempty, each discarded block has length at most three, since the other two blocks and the residual each need a slot. A match weighs two, and any lighter missed block would put the neighbour in (25), padding by zero if necessary. Thus the three blocks exhaust the weight allowance of six. All remaining letters lie in $W$. Three unchanged copies of $a$ would require three matches and force the old pairs, so the rule changes the word.

We use also a version with $B\supseteq X$ in which every member of $J$ expands into at most two $B$ letters and a positive part of $I$ lies outside $4B$. A block of weight less than two has at most three $W$ letters or at most two $W$ letters and one $R$ letter. It therefore expands into at most four $B$ letters. The same proof applies, allowing us to include exceptional $J$ letters in $B$.

To see when these rules suffice for projection we first give a numerical bound. If
$$
 \begin{split}
 &wi+kj\le1,\qquad n\ge3.28,\quad\text{and either}\\
 &x\le1.1\quad\text{or}\quad
 w\le.324,\quad i\ge.98,\quad 2wi+k(k+j)\le2,
 \end{split}
$$
then
$$
                         x+\min(k,j)\le2.02.                  \tag{26}
$$
Indeed put $m=\min(k,j)$. In the first case failure implies $m>.92$, hence $k>.92$, $j<1.1$ and $m\le1$ by $kj\le1$. Thus $i=n-x-j\ge m$ and $xm\le wi+kj\le1$. Since $1.02<x\le1.1$, we obtain $x+m\le x+1/x\le1.1+1/1.1<2.02$. In the second case $(k+m)^2\le2k(k+j)\le4-3.92w$, whence $k+m\le2-.98w$ and $x+m\le2+.02w$.

Project $W$ at cost $w\log3$. If a positive wing survives, (14) and (26) bound the total cost by $2.02\log3<\lambda$, since $p\le k$ and $t\le j$. For a vanishing wing and $x\le1.1$, (15) gives at most $1.1\log6<\lambda$. This settles the first case without any internal minimum degree hypothesis.

For a vanishing wing in the second case assume the original internal minimum in $R$ was $ks+o(s)$ and $4w+3j<3.28$, as verified for the original pivots in (29) below. If $p\le j$, (15) gives at most
$$
                   w\log3+j\log6\le(3.28/3)\log6<\lambda.
$$
If $p>j$ the loop lemma applies. From $k^2\le2-2wi$ we have $k\le\sqrt2-wi/\sqrt2$, and $.98\log5/\sqrt2>\log3$, so
$$
                        w\log3+k\log5\le\lambda.               \tag{27}
$$
In each case (21) excludes the resulting bound.

### Narrow rectangles

*Width lemma.* Every two-rectangle pattern under consideration satisfies
$$
                                 x>1.09.                      \tag{28}
$$

*Proof.* Suppose $x\le1.09$. Keep $X$ fixed with zero in $W$. The graph inside $Y$ has $O(s^{1.001})$ edges including conflicts. Mark the $O(s^{.991})$ wing vertices with more than $s^{.01}$ neighbours in $Y$ and absorb the resulting singles. On the remaining wings maximize membership in $2X$ and $4X$ simultaneously. Later marks or absorption can change only $o(s)$ answers.

If almost all of $Y$ expands into $4X$, price $X$ at $1/4$ and retain the exceptions at price one. The binary rules and (8) give cost at most $x\log8<\lambda$. Hence a positive part lies outside $4X$. Call letters outside $2X$ up to error hard. By the binary lemma and its singleton consequence only one wing can have positively many hard letters.

If that wing is $I$, take $B$ to be $X$ together with the exceptional hard letters of $J$. Maximize membership of $I$ in $4B$ with this $B$ fixed. Either almost all of $I$ expands into $4B$, giving the same price bound with $B$ in place of $X$, or the ternary lemma applies and projection gives a contradiction.

Suppose then that the hard letters are in $J$. If they miss only $o(s^2)$ pairs to $W$, they are full to $X$ since $K,J$ is full. Permit all pairs with an end in $X$ and use the positive subset outside $4X$ as neighbours at almost every member of $X$. The test for (25) with first core $X$ and empty $R$ gives ternary rules on $X$ alone, contradicting (6).

It remains to turn a substantial set of omissions to $W$ into a change of pivot, so that the hard letters occur in the first wing. Call two distinct vertices *twins* if their neighbourhoods differ in at most $\delta$ places. For any nonadjacent nontwins $y,z'\in Y$ choose a member of the old $I$ adjacent to neither and seeing all but $o(s)$ of $W$. This is possible because the two vertices each have at most $s^{.01}$ neighbours in the remaining wing. Applying (11) with $y,z'$ first shows that at most $\delta+o(s)$ members of $W$ miss both.

Write $D$ for the hard letters in $J$ and $m_c$ for the number of them missed by $c\in W$. We are assuming $\sum_{c\in W}m_c\gg s^2$. Counting common omissions and applying Cauchy–Schwarz gives
$$
 \sum_{y,z'\in D}|W\setminus(N(y)\cup N(z'))|
       =\sum_{c\in W}m_c^2
       \ge |W|^{-1}\Bigl(\sum_{c\in W}m_c\Bigr)^2\gg s^3 .
$$
Diagonal and adjacent pairs contribute $o(s^3)$ by sparsity, as do nonadjacent nontwins by the preceding bound. Deleting the $o(s)$ atypical members of $D$ that may miss many members of $K$ also costs $o(s^3)$. Hence some $v\in D$ contributes $\gg s^2$ with its nonadjacent twins. Since each summand is at most $|W\setminus N(v)|$ and there are only $O(s)$ summands, $v$ misses a positive part of $W$ and has positively many nonadjacent hard twins. It sees almost all of $K$.

Put $W'=(N(v)\cap X)\cup\{0\}$ and $K'=X\setminus W'$. Both are positive and $|K'\setminus W|=o(s)$. Mark $v$ and its at most $s^{.01}$ neighbours in $Y$. Take $I'$ to be its twins among the remaining wing vertices and $J'$ the rest. Each $y\in I'$ misses at most $\delta+O(1)$ members of $W'$, and
$$
           |N(y)\setminus W'|\le\delta+|N(v)\cap Y|+O(1)
$$
on the unmarked vertices. Each member of $J'$ misses only $o(s)$ of $K'$, since its omissions there are common omissions with $v$ apart from at most the exceptional $o(s)$ members outside $W$. Almost all of the old $I$ lie in $J'$ since they see almost all of $W$. Edges inside $J'$ were already counted inside $Y$. Together these estimates leave $O(s^{1.001})$ forbidden edges, so we can absorb again.

The target $X$ has stayed fixed. Thus the new first wing retains a positive set of hard twins after marking and absorption. By (23) the second wing now has only $o(s)$ hard letters. This is precisely the first case of the proof, settled by pricing $B$ or applying the ternary lemma. This proves (28).

### The original two pivots

*Pivot bounds.* For the two positive rectangles obtained by using minimum degrees, (12), (24) and (28) imply
$$
 \begin{gathered}
 w<.323,\qquad i\ge.98,\qquad k+j\le2.30-2.13w,\\
 4w+3j<3.28,\qquad w\log8+(k+j)\log(8/3)<\lambda.              \tag{29}
 \end{gathered}
$$

*Proof.* We have $w<k$. Otherwise $wi+\max(w,k)j=w(n-x)\ge x(n-x)/2>1$, since $x(3.28-x)>2$ on $[1.09,2]$. If $k\le2w$, substitute $i>3.28-w-k-j$ into $2wi+k(k+j)\le2$ for $j\le k$ and into $wi+kj\le1$ for $j\ge k$. The coefficient of $j$ in the first lower bound is nonpositive and in the second nonnegative. Both bounds are weakest at $j=k$, giving
$$
                    1\ge w(3.28-w-2k)+k^2 .
$$
For $w\le.545$ the right side is at least $1.1881-1.08w+2w^2>1$ by $k\ge1.09-w\ge w$. For $.545\le w\le1$ it is at least $3.28w-2w^2>1$ by $k\ge w$. Thus $k>2w$. We next obtain
$$
 (k-2w)(k+j)\le2-6.56w+2w^2,\qquad
                   1.1881+2.20w+w^2\le2,
$$
where the first inequality follows by substituting for $i$ in $2wi+k(k+j)\le2$. Since $w<2/3$ by $k>2w$ and $x\le2$, positivity of $2-6.56w+2w^2$ gives $w<.545$. Thus $k(k-2w)$ is increasing from $1.09-w$ onwards. Substituting this lower endpoint for $k$ and zero for $j$ gives the second inequality and hence $w<.323$.

We can now replace $k-2w$ by $1.09-3w>0$ in the first inequality. Comparing the resulting upper bound on $k+j$ with $2.30-2.13w$, and using $j\le(k+j)-(1.09-w)$ for the bound on $4w+3j$, reduces the two comparisons to positivity of $.507-2.6617w+4.39w^2$ and $1.1395-7.60w+15w^2$ respectively. Both quadratics have positive leading coefficient and negative discriminant. Now (24) gives $i\ge.98$. The logarithmic inequality follows on substituting the bound for $k+j$ and using $\log8<2.080$ and $\log(8/3)<.981$.

### Eliminating the first wing

With the original parts fixed, maximize membership of $I$ in $W+(W\cup R)$ and $2W+(W\cup R)$ and of $R$ in $2W$. The pivot bounds allow us to apply (25)–(27), so almost every member of $I$ expands into $2W+(W\cup R)$. If almost all expand into $W+(W\cup R)$, give $W$ price $1/4$ and $R$ price $3/4$, retaining exceptional letters at price one. The cost in (8) is at most $w\log8+(k+j)\log(8/3)$, contrary to (29) and (21). Thus positively many $I$ letters lie outside the shorter sum.

We shall lower the price of $R$ by expanding as much of it as possible into $2W$. Let $F$ include all matching errors and let $Q$ consist of the vertices of $R\setminus(2W+F)$ left after omitting $o(s)$ nonisolated vertices. If $Q$ spans more than $s^{1.001}$ ordinary edges, take one as the third pair in the first row of (23), using two neighbours outside $W+(W\cup R)$ up to $F$.

To justify the choice, take the two ends first in reverse cancellation order. The first choice excludes $O(d^{42})$ possible ends, each incident to $O(s)$ edges. For each admissible first end the second choice excludes another $O(d^{42})$ partners. Thus we lose $O(s d^{42})=o(s^{1.001})$ edges for $d=\lceil s^{.00001}\rceil$. Then choose the two wing neighbours.

Four matches leave two $W$ letters. Suppose a singleton outside $W$ remains. If one end of the edge was missed, both discarded slots must be $W$ partners for the two $I$ entries. This would put that end in $2W+F$. If an $I$ entry was missed, the other needs a discarded $W$ partner. The other discarded slot cannot belong to $I$, since it too would need a $W$ partner. Thus the missed neighbour lies in the excluded shorter sum up to $F$. Both cases are impossible, so $W$ has binary rules on $W$ alone. The projection estimates (26)–(27) now apply with an even smaller first cost.

It follows that $Q$ spans at most $s^{1.001}$ ordinary edges. Each vertex in $Q$ has at least $ks+o(s)$ neighbours in $R$, of which at most $|R|-|Q|$ lie outside $Q$. Counting internal incidences gives
$$
           |Q|(|Q|-js-o(s))\le 2s^{1.001}+o(s^2),
$$
where conflicts account for the last term. Thus $|Q|\le js+o(s)$, also when $Q$ has zero limiting size. Retain $W$ at price $1/8$, and $Q$ and the omitted vertices of $R$ at price $1/4$. Every other member of $R$ expands into $2W$, so every $R$ letter costs at most $1/4$. The expansion (25) of almost every $I$ letter therefore costs at most one, and we retain exceptions at price one. By (8) the cost is at most $(4w+3j)\log2<\lambda$. This excludes the original two positive rectangles.

## 10. A rectangle and a clique

When the second wing disappears, its core is nearly a clique. We can still exclude the original pivots by charging the ternary rules on the clique and the binary rules on the rectangle the same price. We also need bounds for other choices of pivot.

### Mixed lengths

Suppose $W,I$ is a full rectangle with $w,i>0$ and the remaining part $R$ of limiting size $r>0$ a clique up to $o(s^2)$ missing pairs. Assume only $O(s^{1.001})$ ordinary edges join $I$ to vertices outside $W$. After absorption $I$ has partners only in $W$.

*Clique lemma.* Almost every letter of $W$ and $I$ has a binary rule and almost every letter of $R$ a ternary rule. If almost all of $I$ expands into (25), we can choose these rules so that each side costs at most two at the prices below.

*Proof.* Use an ordinary edge inside $R$ avoiding the exceptional translates as third pair in rows one and three of (23). With four matches and an unchanged residual, both $I$ entries must take the two $W$ partners, forcing a return. This gives the binary rules.

At $v\in R$ three neighbours in $R$ give a ternary rule or force a loop occupied at the input radius. In the latter case use
$$
                        (v,v),\quad(v,y),\quad(a,i'),
                 \qquad y\in R,\ a\in W,\ i'\in I .
$$
Cancel $y,a,i'$. Three unchanged copies of $v$ would force $i'$ to take $a$ and reproduce the original pairs. Before expansion the determinant bound and the degree sum now give
$$
                 n+.59r>3.27,\qquad 2wi+r^2\le2,             \tag{30}
$$
since $\log3<1.59\log2$, $3.27\log2<\lambda$ and the rectangle and clique count disjoint incidences.

Maximize membership of $I$ in (25). If almost all of $I$ expands there, price $W,R$ and exceptional $I$ letters at $1/4,1/2,1$ respectively. Each expansion costs at most one, so each side of a binary rule costs at most two.

For a ternary rule the left side costs $3/2$. A miss leaves at most two outputs. With three matches give $W,R,I$ weights $0,1,2$. The cancelled terms, either three clique neighbours or $y,a,i'$, weigh three. Each pair weighs at most two, so the residual weighs at most three. Each term costs at most $1/4$ plus $3/8$ times its weight. Thus the right side costs at most $3/4+9/8<2$, proving the lemma.

In the expansion case (8) with multiplier two therefore gives cost at most
$$
                              (3w+2r)\log2 .                  \tag{31}
$$
If the expansion fails on a positive part, the ternary lemma gives rules on $W$ alone. When $w\log3<\lambda$, project at this cost, leaving just the clique. If the retained size vanishes, put the survivors into the error and use (6). Otherwise almost every retained vertex has linearly many neighbours, since only $o(s^2)$ pairs are missing. The loop lemma gives cost at most $w\log3+r\log5$, and (15) gives $w\log3+r\log6$.

In particular every such pattern satisfies
$$
                                 w+r>.99,                     \tag{32}
$$
since for $w+r\le.99$ both (31) and the rough estimate are strictly below $\lambda$.

### The original pivots

When $j=0$ and $k>0$ put the negligible $J$ in $W$ as exceptional roots. The remainder is a clique up to $o(s^2)$ omissions, with $r=k$, since its original minimum internal degree was $ks+o(s)$. Here (12) gives $w^2+r^2+wi\le2$ as well. We claim that
$$
                  w<.45,\quad i\ge.98,\quad 3w+2r\le3.27 .
$$
Indeed $w\le\sqrt2$. Insert $i>3.27-w-1.59r$ into $w^2+r^2+wi\le2$ and complete the square in $r$. This gives $3.27w-.795^2 w^2<2$, whence $w<.8$. Doing the same in the second inequality of (30) gives $6.54w-(2+1.59^2)w^2<2$, excluding $[.45,.8]$ by concavity. If $i<.98$, then
$$
 2wi+r^2>2wi+(3.27-w-i)^2/1.59^2
             \ge1.96w+(2.29-w)^2/1.59^2>2,
$$
since the middle expression decreases with $i$ on this range and its value at $.98$ increases with $w$. Finally, if $r>1.635-1.5w$, then
$$
 2wi+r^2>6.54w-2w^2-3.18wr+r^2>2,
$$
since $1.635-1.5w>1.59w$ and substituting the lower endpoint for $r$ in the middle expression gives, after subtracting two, $5.02w^2-3.5643w+.673225$, positive by its negative discriminant. Thus (31) contradicts (21). In the other case $i\ge.98$ and $2wi+r^2\le2$ give (27) with $r$ in place of $k$, again contradicting (21).

For later pivots we exclude two cases using only (30) and (32). If $r\le w$ and $w+r\le2$, then $w>.495$. For $w\le1.1$ minimize the quadratic in $r$ on $[0,w]$ at $w$ to obtain
$$
        2\ge2wi+r^2>6.54w-2w^2-3.18wr+r^2
                        \ge6.54w-4.18w^2>2.
$$
The last inequality follows by concavity. For $w>1.1$ use $i+.59r>1.27$ from (30) and $w+r\le2$, giving $2wi+r^2>2.2(1.27-.59r)+r^2>2$. Finally $n\le2.16$ is impossible since $r\le\sqrt2$ and $2.16+.59\sqrt2<3.27$.

## 11. Finding the last rectangle

To finish Theorem 3 we choose the pivots twice more. A sparse set of vertices will force a full rectangle with almost all of that set in its wing. The first such rectangle uses so much of the degree sum that its core contains another large sparse set. Applying the same argument there forces a second rectangle whose core is too small for the count of §6.

For a single full rectangle $H,T$ with $h,t>0$, $A\subseteq H+(H\cup T)+E$ and $0\in H$, (14) applies directly, without first moving any letters. Thus $h+\min(h,t)>2.07$ by (21). If $i>0$ and $k=0$ in the original construction, put the negligible $K$ into $W$ as roots. The global minimum gives at least $ws+o(s)$ neighbours per wing vertex. Subtracting the $O(\delta s)$ internal incidences in total leaves only $o(s^2)$ omissions to $W$. This gives a full rectangle with $h(h+t)\le2$ by the global minimum. Yet $h+\min(h,t)\le2$ by $2h\le2$ when $h\le1$ and by $h+t\le2/h$ otherwise. Together with §§9–10 this leaves only $i=0$.

Now $J$ has limiting size $n-x>0$ by (22), and each member has only $O(\delta)$ neighbours in $J$. Almost every member has at least $\max(w,k)s-o(s)$ neighbours in $W\cup K$. We give the selection argument for a general sparse set so that we can apply it first to $J$ and then inside the new core.

### Selection on a sparse side

*Selection lemma.* Let $S$ have positive limiting size and internal maximum degree $O(s^{.001})$, and put $q=\lim |V\setminus S|/s$. We can obtain two positive full rectangles of total core size at most $q$, a single full rectangle with almost all of $S$ in its wing, or a full rectangle and a clique with almost all of $S$ in the wing and $w'+r'\le q$. In the clique case $w'$ is the limiting degree divided by $s$ of a pivot in $S$. We may omit $o(s)$ atypical members from $S$ when selecting pivots, leaving them in the graph. Primes denote the new sizes. In each case we obtain the corresponding cover by absorbing sparse forbidden pairs.

*Proof.* Suppose first that some $p\in S$ has positively many twins in $S$ in the sense of §9. Use $p$ as first pivot. Its neighbourhood meets $S$ in only $O(s^{.001})$ vertices, so its first wing $I$ is positive. Take a second pivot of minimum internal degree in the remainder $R$ as in §5. If a positive part of $S$ remains in $R$, a vertex there has at most $(q-w')s+o(s)$ neighbours in $R$, by sparsity in $S$. Otherwise $|R|$ itself is at most this large. Thus the two core widths sum to at most $q$.

If the second core is positive, we have either two rectangles or, when the second wing is negligible, a rectangle and a clique as in §10. A clique with $o(s^2)$ missing pairs cannot contain a positive subset of $S$, so in the latter case almost all of $S$ is in the first wing.

If the second core is negligible, put it in the first core as extra roots. The remaining wing $Y=I\cup J$ has $O(s\delta)$ internal incidences, since each member of $I$ has $O(\delta)$ neighbours outside $N(p)$ and each member of $J$ has $O(\delta)$ neighbours in $J$. This gives no individual bound from $J$ into $I$. To obtain one, move every vertex of $Y$ of internal degree greater than $s^{.001}$ to the core as a root. There are $O(s\delta/s^{.001})=o(s)$ such vertices since $\delta=O(s^{.0004})$. Call the enlarged core $B$ and the remaining wing $Y$. Thus $B$ differs from $N(p)$ by $o(s)$ vertices and the old twins still supply a positive set in $Y$ full to $B$.

Suppose instead that no vertex has positively many twins in $S$. By sparsity choose nonadjacent nontwins $p,q'\in S$ and put $B=N(p)\cup N(q')$, $Y=V\setminus B$. Applying (11) to $p,q'$ and each vertex of $Y$ bounds the degree in $Y$ by $\delta$.

In both constructions $B$ meets $S$ negligibly. We now have one or two vertices, called anchors, with no neighbours in $Y$ and whose neighbourhoods cover all but $o(s)$ of $B$. If $B,Y$ is full, the bound on internal degrees in $Y$ permits absorption and gives the single rectangle.

Otherwise pass to a subsequence with $\gg s^2$ omissions. For nonadjacent nontwins $y,z'\in Y$, (11) bounds the neighbours of each anchor outside $N(y)\cup N(z')$ by $\delta$. Thus $y,z'$ miss at most $2\delta+o(s)$ common members of $B$. Sum the squares of the omission counts over $B$ as in §9, using the entire wing $Y$. The sum is $\gg s^3$, and again only nonadjacent twins can contribute on this scale. We obtain $v\in Y$ missing a positive part of $B$ and having positively many nonadjacent twins in $Y$.

Put $W'=N(v)\cap B$, $K'=B\setminus W'$. The global minimum gives $w'>0$ since $v$ has at most $s^{.001}$ neighbours in $Y$. Mark $v$ and those neighbours. Take $I'$ to be the twins of $v$ in $Y\setminus N(v)$ and $J'$ the rest of that set. The first rectangle is full by the twin condition. Each member of $I'$ has at most $\delta+s^{.001}$ neighbours outside $W'$. The omissions of a member of $J'$ in $K'$ are precisely its common omissions in $B$ with $v$, hence number $o(s)$. This gives fullness of the second rectangle. Edges inside $J'$ were already sparse in $Y$, so there are $O(s^{1.001})$ forbidden edges. The new core width is at most $q$ since $B$ meets $S$ negligibly.

It remains to check that $J'$ is positive. With one anchor the original twins see almost all of $B$, whereas each new twin misses a positive fraction. With two anchors a positive subset of $S$ in $I'$ would give a contradiction. Any two of its members miss all but $O(\delta)$ of $K'$, so the common-omission bound forces each nonadjacent pair among them to be twins. By sparsity a member of this subset would have positively many twins in $S$. Thus almost all of $S$ lies in $J'$ in this case. This proves the lemma without assuming transitivity of the twin relation.

### Applying selection twice

For $S=J$ we have $q=x\le2$. Two rectangles would force $n>3.28$ by (24). But (12) with $i=0$ gives $x(n-x)\le2$, since $\max(w,k)\ge x/2$. Hence $x<1.09$ as $x(3.28-x)>2$ on $[1.09,2]$. The new total core width would be at most $x$, contrary to (28). In the clique case the pivot degree gives $w'\ge\max(w,k)\ge x/2$, so $r'\le w'$ and §10 applies.

We therefore obtain a single full rectangle $H,T$ with almost all of $J$ in $T$. Counting the rectangle gives $ht\le1$. Keeping track of the old cores as well gives
$$
                         h^2/2+ht\le2.                        \tag{33}
$$
Indeed the old cores contribute at least $w^2+k^2\ge x^2/2$ to the degree sum divided by $s^2$. The disjoint contribution of the old $J$ is at least $hj$ because almost all of its members belong to the new wing full to $H$. Since $x-h=t-j\ge0$, we have $(x^2-h^2)/2\ge h(t-j)$. Adding this to $h^2/2+hj$ gives (33).

Now $h+\min(h,t)>2.07$ gives $h>1.035$ and, by $ht\le1$, $h+1/h>2.07$. Thus $h>1.30$ and $t<.77$. By (33), $n^2\le4+t^2$, so $n>2.07$ gives $t>.53$ and $t<.77$ gives $n<2.16$. Consequently $ht>t(2.07-t)>.53(2.07-.53)>.816$. After counting the rectangle in both directions there are at most $(e+o(1))s^2$ ordered internal incidences in $H$, where $e=2-2ht<.368$.

To find a sparse subset of $H$ use the two pivots in the induced graph on $H$. Let the successive minimum degrees be $d_1,d_2$. Each of the $d_1$ vertices of the first core has at least $d_1$ neighbours in $H$, and each of the $d_2$ vertices of the second has at least $d_2$ in the remainder. Since the cores are disjoint, $d_1^2+d_2^2\le(e+o(1))s^2$. By Cauchy–Schwarz their union has size at most $(\sqrt{2e}+o(1))s$. The union of the two wings is therefore a set $S\subseteq H$ with $O(\delta s)$ internal edges and limiting size
$$
                        v\ge h-\sqrt{2e}=h-2\sqrt{1-ht}.
$$
Remove vertices of internal degree greater than $s^{.001}$ from $S$, losing $o(s)$ vertices. Apply the selection lemma again in the ambient graph. Two rectangles and the clique case are excluded by $n<2.16$. Thus the new wing contains almost all of $S$.

At most $ts+o(s)$ members of the new core can lie outside $H$, so at least $(h'-t)_+s-o(s)$ belong to $H$. They are disjoint from the part of $S$ in the new wing. By fullness only $o(s^2)$ pairs between these sets are missing. Counting both incidences of each such edge inside $H$ gives $2(h'-t)_+v\le e$, or
$$
                             h'\le t+(1-ht)/v .
$$
For $t\ge.65$ we have $1-ht<.078$ by $h>2.07-t$, so $v>1.30-2\sqrt{.078}>.74$. For $t<.65$ we have $h>1.42$, $1-ht<.184$ and $v>1.42-2\sqrt{.184}>.56$. In either case $h'<1.02$, contradicting $h'+\min(h',n-h')>2.07$. This proves Theorem 3.

### Conclusion

If the lower bound of Theorem 1 failed for a fixed $0<\varepsilon<1/2$ along a sequence with $P\to\infty$, then $\log P/s>\log5/\sqrt{1/2-\varepsilon}>\lambda$. Theorem 2 supplies one fixed cover constant and Theorem 3 contradicts this inequality. For $\varepsilon\ge1/2$ the lower bound is immediate. Together with §2 this proves Theorem 1.

## 12. Formalization

The whole argument is formalized in Lean 4 with Mathlib, in the repository [no-unique-triple-sums](https://github.com/mkwatson/no-unique-triple-sums). Theorem 1 is `TripleSums.sharp_triple_minimum`, Theorem 2 is `TripleSums.exists_linear_cover` and Theorem 3 is `TripleSums.linear_cover_sharp_triple_lower`. They depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The library follows the sections of this paper, and its README lists the modules for each section.

A reader moving between the two texts should know three things. The contraction lemma of §5 is proved only in Lean, as `rank_one_contraction`; we state it and explain the splitting idea but do not reproduce its finite case analysis. Where the text passes to subsequences as $P\to\infty$, the formal proofs instead fix explicit tolerances, so every threshold is explicit there. And the formal determinant bounds, `priced_rule_bound` in §4 and its weighted form `weighted_rule_bound` in §10, carry a factor $O(s)^e$ for $e$ generators. This is harmless for the covers (1), where $e\log s=o(s)$, but not for general cheap errors, which is why the proof of (8) in the text uses the sharper binomial estimate. The four tests of §9 are `two_rectangle_rules` and the numerical inequalities there are `two_rectangle_prices`.

## References

[1] B. Green, [100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16), Problem 27, p. 16.

[2] Z. Li, [The minimum size of sets with no unique sums](https://doi.org/10.5281/zenodo.25440649), Zenodo (2026), Theorem 1.1.

[3] J.-L. Cao and Y. Yuan, [A second-logarithm lower bound for sets with no unique sums](https://arxiv.org/abs/2608.06728v1), arXiv:2608.06728v1 (2026), Theorem 1.3.

[4] M. Watson, [The minimum size of a set with no unique sums](https://doi.org/10.5281/zenodo.25604343), Zenodo (2026), Theorem 1 and Lemma 7.

[5] M. Watson, [Coincidence laws for finite sumsets and linear systems](https://doi.org/10.5281/zenodo.25589775), Zenodo (2026), Theorem 1.

[6] M. Watson, [Unique differences and unique sums in finite abelian groups](https://doi.org/10.5281/zenodo.25604480), Zenodo (2026), §7.

[7] J. Hou and K. Yang, [Random repair trees and the least size of a set with no unique sums](https://arxiv.org/abs/2612.42742v1), arXiv:2612.42742v1 (2026), Lemma 3.2 and Step 2 of §3.
