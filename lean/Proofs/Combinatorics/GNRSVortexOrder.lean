import Proofs.Combinatorics.GNRSVortexExclusion
import Proofs.Combinatorics.GNRSPolygonExpand
import Proofs.Combinatorics.GNRSBagMinor
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Perimeter order under contraction of the base

Combinatorial input for §11.2 of `Papers/gnrs-article.tex`. The
clean disc is used through the obstruction to two disjoint connected
sets joining alternating sites. A base edge of the terminal quotient
gives a connected union of two fibers by Mathlib's
`SimpleGraph.connected_induce_union`. Hence the quotient edges are
noncrossing for *every* connected-fiber contraction.

Only region vertices incident with the base need a designated site.
Sites can become vacant on restriction to a component. This convention
also permits the empty region, by taking one empty bag.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Problem Steiner Assembly

variable {V : Type*} {G F : SimpleGraph V} {Z : Set V} {n w : ℕ}

/-- The two alternating connections forbidden by a clean disc.
The unneeded values of `pos` outside the perimeter are arbitrary. -/
def Clean (F : SimpleGraph V) (Z : Set V) (pos : V → Fin (n+1)) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ d ∈ Z,
    pos a < pos b → pos b < pos c → pos c < pos d →
    ∀ A C : Set V, (F.induce A).Connected → (F.induce C).Connected →
    Disjoint A C → a ∈ A → c ∈ A → b ∈ C → d ∈ C → False

/-- A cyclic family of bags and a compatible order in the base.
Here `w` is a bound on the actual bag size.
We allow several vertices at a site, and count them all in its bag. -/
structure Ordered (G : SimpleGraph V) (Z : Set V) (F : SimpleGraph V) (w n : ℕ)
    extends Base G Z F where
  /-- Bags on the original vertex type for convenient restriction. -/
  bag : Fin (n+1) → Set V
  small : ∀ i, (bag i).ncard ≤ w
  occurs : ∀ x ∈ Z, Polygon.Occurs bag x
  extra : ∀ x y, G.Adj x y → ¬ F.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  /-- Position of a perimeter vertex. -/
  pos : V → Fin (n+1)
  site : ∀ x ∈ Z, ∀ y, F.Adj x y → x ∈ bag (pos x)
  clean : Clean F Z pos

namespace Ordered
variable (D : Ordered G Z F w n) {f : V → Z} {a b : Z}

/-- Adjacent labels join their two terminals in the base. -/
lemma bridge (h : Labeled F Z ∅ f) (e : (quotient F f).Adj a b) :
    (F.induce ({z | f z = a} ∪ {z | f z = b})).Connected := by
  obtain ⟨_,x,y,hx,hy,edge⟩ := e
  exact connected_induce_union (h.fiber a).preconnected (h.fiber b).preconnected hx hy edge

/-- The terminal itself has an incident edge, even if it was not
the endpoint witnessing the quotient edge. -/
lemma incident (h : Labeled F Z ∅ f) (e : (quotient F f).Adj a b) :
    ∃ y, F.Adj a.val y := by
  obtain ⟨_,x,y,hx,_,edge⟩ := e
  by_cases eq : a.val = x
  · exact ⟨y, eq.symm ▸ edge⟩
  obtain ⟨p,_⟩ := h.path x (Set.notMem_empty _)
  rw [hx] at p
  exact p.reachable.nonempty_neighborSet_right (Ne.symm eq)

/-- Ordered pairs of sites occupied by quotient edges. -/
def chords (D : Ordered G Z F w n) (f : V → Z) : Polygon.Chords n :=
  {p | ∃ x y : Z, (quotient F f).Adj x y ∧ D.pos x = p.1 ∧ D.pos y = p.2}

/-- Two interleaving quotient edges would join four different
fibers in pairs, contradicting the original order obstruction. -/
theorem compatible (h : Labeled F Z ∅ f) : Polygon.Compatible (D.chords f) := by
  rintro i j k l ij jk kl ⟨a,c,e,ai,ck⟩ ⟨b,d,g,bj,dl⟩
  change D.pos a = i at ai
  change D.pos b = j at bj
  change D.pos c = k at ck
  change D.pos d = l at dl
  subst i j k l
  refine D.clean a a.property b b.property c c.property d d.property ij jk kl _ _
    (bridge h e) (bridge h g) ?_ (.inl (h.fixed a).2) (.inr (h.fixed c).2)
      (.inl (h.fixed b).2) (.inr (h.fixed d).2)
  apply Set.disjoint_left.mpr
  intro x ha hb
  change f x = a ∨ f x = c at ha
  change f x = b ∨ f x = d at hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have eq := congrArg (fun z : Z => D.pos z) (ha.symm.trans hb) <;>
    omega

include D

/-- All vortex and terminal vertices use their original occurrence
sets. The covering estimate applies even if some sites are vacant. -/
theorem restored [Finite V] (h : Labeled F Z ∅ f) :
    ∃ T : Decomposition (quotient F f ⊔ (G \ F).induce Z) n,
      ∀ i, (T.bag i).ncard ≤ 3*w := by
  let B (i : Fin (n+1)) : Set Z := {x | x.val ∈ D.bag i}
  have small (i) : (B i).ncard ≤ w :=
    (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h)
      (Subtype.val_injective.injOn (s := B i)) (Set.toFinite (D.bag i))).trans (D.small i)
  apply Polygon.expanded (D.compatible h) small (fun x : Z => D.occurs x x.property)
  intro x y e
  rw [sup_adj, induce_adj, sdiff_adj] at e
  rcases e with e | ⟨e,g⟩
  · obtain ⟨a,ha⟩ := incident h e
    obtain ⟨b,hb⟩ := incident h e.symm
    refine ⟨D.pos x, D.pos y, D.site x x.property a ha, D.site y y.property b hb, ?_⟩
    rcases lt_trichotomy (D.pos x) (D.pos y) with lt | eq | lt
    · exact .inr (.inl ⟨lt,x,y,e,rfl,rfl⟩)
    · exact .inl eq
    · exact .inr (.inr ⟨lt,y,x,e.symm,rfl,rfl⟩)
  · obtain ⟨i,hx,hy⟩ := D.extra _ _ e g
    exact ⟨i,i,hx,hy,.inl rfl⟩

/-- The base and the perimeter alone now give the host's clique
bound, independently of all weightings and contraction choices. -/
theorem excludes [Finite V] {r : ℕ} (gc : G.Connected)
    (base : ¬ Minor (⊤ : SimpleGraph (Fin r)) F) :
    ¬ Minor (⊤ : SimpleGraph (Fin (r + (3*w+1)))) G := by
  apply D.toBase.excludes_union gc base
  intro f h _
  obtain ⟨T,small⟩ := D.restored h
  exact T.excludes small

end Ordered

#print axioms Clean
#print axioms Ordered
#print axioms Ordered.bridge
#print axioms Ordered.incident
#print axioms Ordered.compatible
#print axioms Ordered.restored
#print axioms Ordered.excludes

end GNRS.Vortex
