import VersoManual
import Book.Papers
import Ladder
import ProductCounterexample
import GridGen.Gauge.Seven.Assemble7

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Book

set_option pp.rawOnError true
set_option maxHeartbeats 1000000

#doc (Manual) "Beyond the Paper: Grids" =>

%%%
tag := "grids"
%%%

Source: [`Ladder/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/Ladder)
for height two, [`Grid3/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/Grid3)
for height three,
[`GridGen/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/GridGen) for the
rest, and
[`ProductCounterexample/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/ProductCounterexample)
for the question that started it.

Section 6 of Kirov and Naimi's paper asks whether the Cartesian product of two graphs that are
enumeratively chromatic-choosable at `n` is so again, for `n ≥ 3`. Paths are the simplest factors
there are, and a product of two paths is a rectangular grid. So the question contains a concrete one:
is every grid `k`-ECC for every `k ≥ 3`?

The two questions have parted ways. The general one has the answer no. The one about grids is still
open for small `k`, no counterexample is known, and this chapter is about how much of it is proved.

# The question about products

A complete graph and a star are both chordal, so both are enumeratively chromatic-choosable at every
list size ({ref "chordal"}[First Answers: Chordal Graphs]). Their product need not even be
choosable:

```lean
open SimpleGraph ProductCounterexample in
example (k : ℕ) (hk : 2 ≤ k) : ¬ ((⊤ : SimpleGraph (Fin k)) □ star k).ECCAt k :=
  not_ecc_top_boxProd_star k hk
```

Here `star k` has one leaf for each of the `k!` permutations of `k` things. The product consists of
one copy of the complete graph for the centre of the star and one for each leaf. Give every vertex of
the central copy the list $`\{0, \dots, k-1\}`. However that copy is coloured, its colours form a
permutation, and the leaf copy that belongs to this permutation is where the trouble is: at each of
its vertices the list has one colour that the central copy has just used, and $`k - 1` further
colours, the same at every vertex. That leaves $`k - 1` colours for `k` mutually adjacent vertices.

So there is no colouring at all from these lists, while the product is `k`-colourable. This is the
standard example of a product that is harder to colour from lists than its factors, due to
Borowiecki, Jendrol', Král' and Miškuf {citep borowiecki}[] and to Kaul and Mudrock
{citep kaulMudrockProduct}[]. The only thing added here is the remark that it answers Kirov and
Naimi's question:

```lean
open ProductCounterexample in
example : ¬ ProductQuestion := not_productQuestion
```

The example uses a vertex of enormous degree, so it says nothing about grids. They have to be treated
on their own.

# Height two

In this development `pathG m` is the path of *length* `m`, with `m + 1` vertices. So
`pathG 1 □ pathG n` is the ladder with `n + 1` rungs.

```lean
open SimpleGraph ListColoring in
example {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : (pathG 1 □ pathG n).ECCAt k :=
  ecc_boxProd_pathG_one hk n
```

The bound `3` is best possible: the grid with two rows and three columns is not `2`-ECC. The count
for equal lists has a closed form, because every rung can be followed by the same number
$`k^2 - 3k + 3` of next rungs:

```lean
open SimpleGraph ListColoring in
example {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (pathG 1 □ pathG n).colConst k = k * (k - 1) * (k * k - 3 * k + 3) ^ n :=
  colConst_boxProd_pathG_one hk n
```

The proof adds one rung at a time. It would be finished if each new rung multiplied the number of
colourings by at least $`k^2 - 3k + 3`, whatever the lists. For a single state this is false: the last
rung can have colours `(a, b)` with one continuation too few. What saves the argument is that such
states cannot carry too much of the total. For every pair `(a, b)`,

> the colourings whose last rung has `a` on top, plus those whose last rung has `b` below, are at most
> all colourings together.

This inequality holds for the first rung, where it says $`2k \le k^2 - k` and so uses `k ≥ 3`. It is
preserved when a rung is added, and it pays for the missing continuation.

# Taller grids

From height three on, the number of colourings for equal lists is no longer a geometric sequence. A
column has several patterns — which of its cells have equal colours — and these have different numbers
of continuations. No bound for one column at a time can be exact.

The replacement is a telescoping sum. Colour the first `j` columns from their lists, and count the
ways to finish the other columns *as if the lists were equal*. For `j = 0` this is the count for equal
lists, and after the last column it is the count for the given lists. So it is enough that no step
from `j` to `j + 1` decreases the number. Each step is a statement about a few neighbouring columns,
the same for every width of the grid.

For a fixed height and a fixed `k` that is a finite problem, though a large one, and the proofs for
small heights are of this kind: inequalities on paper as far as they go, and a finite remainder
checked by Lean's kernel. Here are the statements.

```lean
open SimpleGraph ListColoring in
example : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ n : ℕ, (pathG 2 □ pathG n).ECCAt k
```

```lean
open SimpleGraph ListColoring in
example : Prop :=
  ∀ {k : ℕ}, 4 ≤ k → ∀ n : ℕ, (pathG 3 □ pathG n).ECCAt k
```

```lean
open SimpleGraph ListColoring in
example : Prop :=
  ∀ {k : ℕ}, 5 ≤ k → ∀ n : ℕ, (pathG 4 □ pathG n).ECCAt k
```

```lean
open SimpleGraph ListColoring in
example : Prop :=
  ∀ {k : ℕ}, 6 ≤ k → ∀ n : ℕ, (pathG 5 □ pathG n).ECCAt k
```

*A warning about these four blocks.* Everywhere else in this book a displayed statement is followed by
its proof. These four are only statements: Lean has checked that they are well formed, and nothing
more. The theorems are proved in the library, as `ecc_boxProd_pathG_two_of_three` for height three and
as `ecc_boxProd_pathG_three`, `ecc_boxProd_pathG_four` and `ecc_boxProd_pathG_five` for heights four,
five and six. But their finite parts take up to an hour or more of kernel evaluation each, too much to
repeat whenever the book is built. The comparator checks them against exactly these statements
({ref "readingchallenge"}[Reading `Challenge.lean`]).

The case of height three and `k = 3` is different again. There the inequality for one step is false,
and the proof uses entropy: it builds a random colouring from the lists, column by column, out of
22,157 small couplings checked by the kernel, and shows that this random colouring has at least as
much entropy as there would be with equal lists.

# Every grid, from seven colours

The method for a fixed height gets more expensive with each row. One theorem does all heights at
once, and this one is again displayed with its proof:

```lean
open SimpleGraph ListColoring in
example {k : ℕ} (hk : 7 ≤ k) (r n : ℕ) : (pathG r □ pathG n).ECCAt k :=
  ecc_boxProd_pathG_of_seven hk r n
```

The difficulty in the telescoping sum is the phrase "as if the lists were equal". To continue a
column coloured from its lists by columns coloured from $`\{0, \dots, k-1\}`, the colours have to be
translated. Translating them by their size, the obvious choice, makes an error in one row spread to
every other row, and that is why the cost grew with the height.

Here each column gets its own translation: a bijection from every list to $`\{0, \dots, k-1\}`, chosen
so that a colour that two vertically adjacent cells share is translated in the same way in both. Then
proper colourings stay proper within the column, and an error stays where it is made. What is counted
at each step is no longer a list colouring but a *correspondence colouring* in the sense of Dvořák and
Postle {citep dvorakPostle}[], in which each edge has its own rule for which colours conflict.

Passing from one column to the next changes the translation, and that has a gain and a loss.

* *The gain.* If a colour in a cell is missing in the next cell of the row, one conflict between the two
  columns disappears. At least a fixed fraction of all colourings, independent of the height, makes use
  of the freedom.
* *The loss.* The two translations may differ by exchanging two labels below some row. The colourings
  are matched by exchanging the two colours along a chain, as Kempe did. This fails only if a chain of
  the two colours crosses the row where the exchange stops, and a longer chain is less likely. Summing
  over the possible chains bounds the loss, again independently of the height.

The theorem holds when the gain exceeds the loss. At `k = 8` that is a comparison of about `0.0054`
with `0.0047`. At `k = 7` this accounting fails by a factor of about four, and each exchange has to be
compared with the particular conflict whose disappearance pays for it. The tightest inequality in that
proof has a margin of about `0.0006`.

# What is open

:::table +header (align := left)
*
  * height
  * proved for
  * open
*
  * two, three
  * every `k ≥ 3`
  * nothing
*
  * four
  * every `k ≥ 4`
  * `k = 3`
*
  * five
  * every `k ≥ 5`
  * `k = 3, 4`
*
  * six
  * every `k ≥ 6`
  * `3 ≤ k ≤ 5`
*
  * seven or more
  * every `k ≥ 7`
  * `3 ≤ k ≤ 6`
:::

The numbers in the middle column say more about the methods than about grids. Computer searches for a
counterexample with fewer colours have found none.
