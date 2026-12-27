import Proofs.Combinatorics.GNRSDiscPath

/-!
# Disjoint terminal paths for leap augmentation

We use connected vertex sets as reserves just as in `GNRS.Ear.Routes`.
A path can be taken inside each set using Mathlib's
`SimpleGraph.Connected.exists_isPath`. Requiring the precise intersection
with the terminal set guarantees that a simple path between the marked
ends has no internal terminal. During rerouting the indices stay fixed,
so we can preserve the class of each major endpoint separately.

See Kawarabayashi, Thomas and Wollan, arXiv:2010.12397, `secSpaths.tex`.
-/

namespace GNRS.Augment
open SimpleGraph Set

variable {V I J : Type*}

/-- One connected reserve per pair. The first endpoint is the designated
major endpoint. Distinct colors will enforce that the ends differ. -/
structure Pairs (G : SimpleGraph V) (X : Set V) (Q : I → Set V) (major minor : I → V) :
    Prop where
  conn : ∀ i, (G.induce (Q i)).Connected
  ends : ∀ i, Q i ∩ X = {major i, minor i}
  disjoint : Pairwise fun i j => Disjoint (Q i) (Q j)

/-- Disjoint arms to a target set. Each has exactly one terminal. An
arm may be a singleton when the two sets meet. -/
structure Arms (G : SimpleGraph V) (X Y : Set V) (A : J → Set V) (start : J → V) :
    Prop where
  conn : ∀ j, (G.induce (A j)).Connected
  ends : ∀ j, A j ∩ X = {start j}
  hit : ∀ j, (A j ∩ Y).Nonempty
  disjoint : Pairwise fun i j => Disjoint (A i) (A j)

variable {G : SimpleGraph V} {X Y : Set V} {Q : I → Set V} {a b : I → V}
  {A : J → Set V} {s : J → V}

namespace Pairs
variable (P : Pairs G X Q a b)
include P

lemma major_mem (i : I) : a i ∈ Q i :=
  (show a i ∈ Q i ∩ X by rw [P.ends]; simp).1

lemma minor_mem (i : I) : b i ∈ Q i :=
  (show b i ∈ Q i ∩ X by rw [P.ends]; simp).1

lemma major_in (i : I) : a i ∈ X :=
  (show a i ∈ Q i ∩ X by rw [P.ends]; simp).2

lemma minor_in (i : I) : b i ∈ X :=
  (show b i ∈ Q i ∩ X by rw [P.ends]; simp).2

lemma terminal {i : I} {v : V} (hv : v ∈ Q i) (hx : v ∈ X) :
    v = a i ∨ v = b i := by
  have h : v ∈ Q i ∩ X := ⟨hv,hx⟩
  rwa [P.ends, mem_insert_iff, mem_singleton_iff] at h

end Pairs

namespace Arms
variable (R : Arms G X Y A s)
include R

lemma start_mem (j : J) : s j ∈ A j :=
  (show s j ∈ A j ∩ X by rw [R.ends]; simp).1

lemma start_in (j : J) : s j ∈ X :=
  (show s j ∈ A j ∩ X by rw [R.ends]; simp).2

lemma terminal {j : J} {v : V} (hv : v ∈ A j) (hx : v ∈ X) : v = s j := by
  have h : v ∈ A j ∩ X := ⟨hv,hx⟩
  rwa [R.ends, mem_singleton_iff] at h

lemma injective : Function.Injective s := by
  intro i j h
  by_contra ne
  exact Set.disjoint_left.mp (R.disjoint ne) (R.start_mem i) (h.symm ▸ R.start_mem j)

/-- Restrict the linkage to any subset of its indices. -/
lemma restrict {K : Type*} (e : K ↪ J) : Arms G X Y (A ∘ e) (s ∘ e) :=
  ⟨fun i => R.conn (e i), fun i => R.ends (e i), fun i => R.hit (e i),
    fun _ _ ne => R.disjoint (e.injective.ne ne)⟩

end Arms

#print axioms Pairs.terminal
#print axioms Arms.terminal
#print axioms Arms.injective
#print axioms Arms.restrict

end GNRS.Augment
