import Proofs.Combinatorics.GNRSBend
import Proofs.Combinatorics.GNRSDiscEmbedding

/-!
# Realizations of crooked transactions in a society

We use the endpoint conventions of GNRS.Bend. Each chord has a private
connected reserve meeting the entire prescribed rim exactly at the two
ends. Simple paths can be extracted inside these reserves, so extra
intersections between paths or extra rim vertices are not permitted.
The main application is the disk peeling argument of Kawarabayashi,
Thomas and Wollan, arXiv:2010.12397, "Excluding a crooked transaction".
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {S A : Set V} {n k : ℕ} {f : Fin n → V}
  {M N : Bend.Family n} {p : Bend.Chord n} {U : Bend.Chord n → Set V}

/-- A connected reserve for a chord. The two-element condition is
recorded in the matching. -/
structure Route (G : SimpleGraph V) (S : Set V) (f : Fin n → V)
    (p : Bend.Chord n) (A : Set V) : Prop where
  sub : A ⊆ S
  conn : (G.induce A).Connected
  ends : ∀ i, f i ∈ A ↔ i ∈ p

/-- Realize all chords simultaneously with pairwise disjoint reserves. -/
structure Routes (G : SimpleGraph V) (S : Set V) (f : Fin n → V)
    (M : Bend.Family n) (U : Bend.Chord n → Set V) : Prop where
  route : ∀ p ∈ M, Route G S f p (U p)
  disjoint : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (U p) (U q)

/-- A crooked transaction of the specified order in the induced graph. -/
def Crooked (G : SimpleGraph V) (S : Set V) (f : Fin n → V) (k : ℕ) : Prop :=
  ∃ M U, Bend.Crooked M ∧ M.card = k ∧ Routes G S f M U

lemma Route.line (h : Route G S f p A) {i j : Fin n} (hi : i ∈ p) (hj : j ∈ p) :
    ∃ P, Disc.Line G (f i) (f j) P ∧ Disc.nodes P ⊆ A :=
  (Disc.Via.along h.conn Subset.rfl ((h.ends i).mpr hi) ((h.ends j).mpr hj)).line

lemma Routes.mono (h : Routes G S f M U) (s : N ⊆ M) : Routes G S f N U :=
  ⟨fun p hp => h.route p (s hp),
    fun p hp q hq => h.disjoint p (s hp) q (s hq)⟩

/-- Reducing order when at least five paths are available. -/
lemma Crooked.reduce (h : Crooked G S f k.succ) (large : 5 ≤ k.succ) :
    Crooked G S f k := by
  obtain ⟨M,U,c,sz,r⟩ := h
  obtain ⟨p,hp,d⟩ := c.erase (by omega)
  exact ⟨M.erase p,U,d,by rw [Finset.card_erase_of_mem hp,sz,Nat.succ_sub_one],
    r.mono (Finset.erase_subset _ _)⟩

#print axioms Route
#print axioms Routes
#print axioms Crooked
#print axioms Route.line
#print axioms Routes.mono
#print axioms Crooked.reduce
end GNRS.Ear
