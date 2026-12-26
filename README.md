# Spanning forests with a given number of components: the complete graph has the smallest ratios

**Theorem.** A spanning forest of a graph G is a set of edges without a cycle, regarded as a graph on all vertices of G. Let F_s(G) be the
number of spanning forests of G with exactly s components (an isolated vertex is a component, and F_1(G) is the number of spanning
trees). Let K_n be the complete graph on n vertices. For every simple connected graph G on n vertices and 2 <= s <= n,

```math
\frac{F_s(G)}{F_{s-1}(G)}\ \ge\ \frac{F_s(K_n)}{F_{s-1}(K_n)},\qquad\text{with equality only for } G=K_n .
```

Moreover, inclusion between the forests of K_n with s and with s-1 components has the normalized matching property:
for every set S of forests with s components, the forests with s-1 components that contain a member of S are at least the fraction
|S| / F_s(K_n) of all forests with s-1 components.

These are Conjectures 5.8 and 5.10 of [Bencs and Csikvári, arXiv 2609.18611](https://arxiv.org/abs/2609.18611). Their Conjecture 5.7, the
same inequality with F_1 in both denominators, follows.

**Consequence.** Uniform random forests on n labelled vertices with 0, 1, ..., n-1 edges can be coupled so that each contains the one
before. The random graph G(n, p) conditioned to have no cycle is stochastically increasing in p: for p < p' the two random forests can be
coupled so that the first is contained in the second. [Martin and Yeo, arXiv 1709.07514](https://arxiv.org/abs/1709.07514), Sections 1.4.2 and 6,
wrote that they did not know whether these two properties hold.

## Status (2026-12-26)

| | |
|---|---|
| Original questions | Conjectures 5.7, 5.8 and 5.10 are proved. So are the two properties of random forests that Martin and Yeo asked about |
| Not proved | The normalized matching property and the couplings are proved for K_n only. For general graphs the matching property fails, by an example of Bencs and Csikvári, and so do the couplings, by an example of [Shmalo](https://zenodo.org/records/23329433) |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex), 7 pages. Archived at [doi:10.5281/zenodo.25662820](https://doi.org/10.5281/zenodo.25662820). In the note the theorem has the number 1.1 and the consequence the number 1.2 |
| Depends on | Nothing beyond standard facts; no computer calculation |
| Lean | Complete for the three conjectures, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The consequence on random forests is not in Lean |
| Review | No human expert has refereed the proof or the note. Two AI agents (Claude) that had not found the proof checked it line by line and tested it with programs of their own. The first one read an earlier form of the text, without the statement on G(n, p); the second one read the present text. The statements in Lean were compared with the article of Bencs and Csikvári by AI agents (Claude) too |
| Earlier work | Bencs and Csikvári proved the inequality for s = 2 and for the total number of forests. For rooted forests there is a monotone coupling of [Le Jan](https://arxiv.org/abs/2504.21098) (Corollary 4.1). We did not find an earlier answer (search of 2026-12-26). Google Scholar could not be searched, and of the papers that cite Martin and Yeo we read the titles and searched the text of only a few |

## Idea of the proof

Give every pair of forests of K_n that differ by one edge a positive weight, so that each forest with s-1 components has the same total I and
each forest with s components the same total O. Counting the weight on the forests of G gives the inequality, and it is strict
if some edge is missing in G.

1. One tree (s = 2). The weights are defined by recursion from a root. Their formulas contain the mean of the product of 1 + b Z over the sizes b of
   the other branches at the root, for an exponential random variable Z. The two constant sums follow from integration by parts.
   Then take the mean over all roots.
2. Several trees. Multiply the weight by one number and add another one. Both depend only on the sizes of the other components, through
   elementary symmetric polynomials with explicit coefficients. That the sums are constant is a recurrence for the coefficients.

## Check it yourself

The programs were tested with Python 3.12 and need two packages:

```bash
cd checks && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes less than a minute and less than 1 GB of memory.

| Program | What it does |
|---|---|
| `identities.py` | tests the identities and bounds of the proof for many sizes, in exact arithmetic |
| `flow.py` | builds the weights on all labelled forests of K_n, n <= 7, and checks the sums |
| `graphs.py` | checks Conjectures 5.7 and 5.8 from the definitions for all connected graphs with at most 7 vertices |
| `matching.py` | checks Conjecture 5.10 from the definition for n <= 7, with a maximum flow |
| `weights.py` | the formulas of the note, used by the programs `identities.py` and `flow.py` |

Each of the first four programs contains a control, a changed statement that has to fail. The proof does not need the programs. How to
build the Lean proof is described in [lean/README.md](lean/README.md).

## Credit and use of AI

The conjectures, the form of the third one with weights, and the step from it to the second are due to Bencs and Csikvári. The question on
couplings is due to Martin and Yeo.

The proofs, the programs, the Lean files and the text were produced with Anthropic's Claude Opus 5.6, directed by Ignacio Bolívar Centeno.

## Corrections

If you find an error or an earlier source, please open an issue.

## Licence

Text: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
