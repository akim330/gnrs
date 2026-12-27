import Proofs.Combinatorics.GNRSRouteOrder
import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Minimizing connected middles of routed chords

A chord reserves a set of vertices. Its middle is a connected subset
accessible from either end by paths in H inside the reserve. The
reserves are disjoint. No shortest-path convention, canonical hooks
or forbidden interior visits to the rim are needed.

Minimize the downward closure of the family of middles under set
inclusion. Replacing one middle by two proper subsets loses that
middle from the downward closure, even if the two parts together
still cover every vertex. This is the strict improvement needed
when a chord splits into two.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n k : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M N : Family n} {p q : Chord n}

/-- The middle is called the core, and the larger reserve the body. -/
structure Box (V : Type*) where
  body : Set V
  core : Set V

/-- The endpoint can be connected to the middle by edges of H. -/
def Hook (H : SimpleGraph V) (x : V) (B : Box V) :=
  ∃ z ∈ B.core, Via H B.body x z

structure Carries (G H : SimpleGraph V) (f : Fin n → V) (p : Chord n) (B : Box V) : Prop where
  inside : B.core ⊆ B.body
  conn : (G.induce B.core).Connected
  hook : ∀ i ∈ p, Hook H (f i) B

abbrev Boxes (V : Type*) (n : ℕ) := Chord n → Box V

variable {U W : Boxes V n}

structure Packing (G H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) : Prop where
  holds : ∀ p ∈ M, Carries G H f p (U p)
  apart : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (U p).body (U q).body

lemma Packing.mono (h : Packing G H f M U) (s : N ⊆ M) : Packing G H f N U :=
  ⟨fun p hp => h.holds p (s hp),fun p hp q hq => h.apart p (s hp) q (s hq)⟩

/-- Downward closure under all subsets, including disconnected ones. -/
def lower (M : Family n) (U : Boxes V n) : Set (Set V) :=
  {A | ∃ p ∈ M, A ⊆ (U p).core}

def Possible (G H : SimpleGraph V) (f : Fin n → V) (k : ℕ) (L : Set (Set V)) :=
  ∃ M U, Crooked M ∧ M.card = k ∧ Packing G H f M U ∧ lower M U = L

/-- An optimal packing at the specified order. -/
structure Tight (G H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) : Prop extends Packing G H f M U where
  crooked : Crooked M
  least : ∀ L, Possible G H f M.card L → L ⊆ lower M U → lower M U ⊆ L

/-- Start with whole routes as middles and length zero at both
ends. Finite minimality gives the desired packing. -/
theorem tighten [Finite V] {S : Set V} (h : Ear.Crooked G S f k) (H : SimpleGraph V) :
    ∃ M U, Tight G H f M U ∧ M.card = k := by
  obtain ⟨M,A,c,size,r⟩ := h
  let U : Boxes V n := fun p => ⟨A p,A p⟩
  have pack : Packing G H f M U := by
    refine ⟨?_,r.disjoint⟩
    intro p hp
    have t := r.route p hp
    exact ⟨Subset.rfl,t.conn,fun i hi =>
      ⟨f i,(t.ends i).mpr hi,Via.refl H ((t.ends i).mpr hi)⟩⟩
  let X := {L | Possible G H f k L}
  have ne : X.Nonempty := ⟨lower M U,M,U,c,size,pack,rfl⟩
  obtain ⟨L,⟨N,W,d,sz,b,e⟩,min⟩ := X.toFinite.exists_minimal ne
  subst L
  exact ⟨N,W,⟨b,d,fun _ h sub => min (by rw [sz] at h; exact h) sub⟩,sz⟩

/-- Every new core must stay inside some old core to use minimality.
One extra chord is harmless because it can be deleted. -/
theorem Tight.retain (h : Tight G H f M U) (big : 4 ≤ M.card)
    (c : Crooked N) (size : N.card = M.card ∨ N.card = M.card + 1)
    (w : Packing G H f N W) (sub : ∀ q ∈ N, ∃ p ∈ M, (W q).core ⊆ (U p).core) :
    ∀ p ∈ M, ∃ q ∈ N, (U p).core ⊆ (W q).core := by
  obtain ⟨R,r,d,sz⟩ : ∃ R ⊆ N, Crooked R ∧ R.card = M.card := by
    rcases size with a|a
    · exact ⟨N,Finset.Subset.refl _,c,a⟩
    obtain ⟨q,hq,z⟩ := c.erase (by omega)
    exact ⟨_,Finset.erase_subset q _,z,by rw [Finset.card_erase_of_mem hq,a,Nat.succ_sub_one]⟩
  have le : lower R W ⊆ lower M U := by
    rintro A ⟨q,hq,s⟩
    obtain ⟨p,hp,t⟩ := sub q (r hq)
    exact ⟨p,hp,s.trans t⟩
  have rev := h.least _ ⟨R,W,d,sz,w.mono r,rfl⟩ le
  intro p hp
  obtain ⟨q,hq,t⟩ := rev (show (U p).core ∈ lower M U from ⟨p,hp,Subset.rfl⟩)
  exact ⟨q,r hq,t⟩


#print axioms Box
#print axioms Hook
#print axioms Carries
#print axioms Boxes
#print axioms Packing
#print axioms Packing.mono
#print axioms lower
#print axioms Possible
#print axioms Tight
#print axioms tighten
#print axioms Tight.retain

end GNRS.Route
