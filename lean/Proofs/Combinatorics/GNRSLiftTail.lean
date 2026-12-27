import Proofs.Combinatorics.GNRSTilesActiveSlide
import Proofs.Combinatorics.GNRSCylinderHost
import Proofs.Combinatorics.GNRSGrowRelabel

/-!
# Extending routes along columns of a channel

The routes of a child end on the gates of a row of its own channel.
Columns of the parent lead from there to a later row of the parent. We
add these columns at both ends of every route. The result realizes the
same pattern, relabelled by the inclusion of columns.

The combination is stated for arbitrary disjoint connected sets, and
the needed facts about columns are proved separately. The new reserves
are given by an explicit formula, so later files can check which other
sets they avoid.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u

section General
variable {V : Type*} {G H : SimpleGraph V} {A Q S : Set V} {x : V} {n n' : ℕ}

/-- A connected set stays in every set that it cannot leave. -/
theorem stay (c : (G.induce A).Connected) (hx : x ∈ A) (hq : x ∈ Q)
    (step : ∀ u ∈ A, u ∈ Q → ∀ v ∈ A, G.Adj u v → v ∈ Q) : A ⊆ Q := by
  intro y hy
  obtain ⟨p⟩ := c.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  have all : ∀ (u v : A), (G.induce A).Walk u v → u.val ∈ Q → v.val ∈ Q := by
    intro u v p
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun h => ih (step _ (Subtype.property _) h _ (Subtype.property _) e)
  exact all _ _ p hq

/-- Attach finitely many connected sets, each meeting a connected core. -/
theorem attach {I : Type*} (c : (G.induce A).Connected) (C : I → Set V) (q : Finset I)
    (conn : ∀ i ∈ q, (G.induce (C i)).Connected) (hit : ∀ i ∈ q, (A ∩ C i).Nonempty) :
    (G.induce (A ∪ ⋃ i ∈ q, C i)).Connected := by
  induction q using Finset.induction_on with
  | empty =>
    have eq : A ∪ ⋃ i ∈ (∅ : Finset I), C i = A := by simp
    rwa [eq]
  | insert i q _ ih =>
    have old := ih (fun j h => conn j (Finset.mem_insert_of_mem h))
      (fun j h => hit j (Finset.mem_insert_of_mem h))
    obtain ⟨z,hz,hc⟩ := hit i (Finset.mem_insert_self _ _)
    have new := induce_union_connected old.preconnected
      (conn i (Finset.mem_insert_self _ _)).preconnected ⟨z,.inl hz,hc⟩
    have eq : A ∪ ⋃ j ∈ insert i q, C j = (A ∪ ⋃ j ∈ q, C j) ∪ C i := by
      rw [Finset.set_biUnion_insert,Set.union_assoc,Set.union_comm (C i)]
    rwa [eq]

/-- Extend a reserve by the sets C at its ends. The chord is given by
its image p under the inclusion of columns f. -/
def extended (C : Fin n' → Set V) (f : Fin n' → Fin n) (B : Chord n' → Set V)
    (p : Chord n) : Set V :=
  B (Finset.univ.filter (f · ∈ p)) ∪ ⋃ j ∈ Finset.univ.filter (f · ∈ p), C j

theorem extended_image {C : Fin n' → Set V} {f : Fin n' → Fin n} (inj : Function.Injective f)
    (B : Chord n' → Set V) (q : Chord n') :
    extended C f B (q.image f) = B q ∪ ⋃ j ∈ q, C j := by
  have eq : Finset.univ.filter (f · ∈ q.image f) = q := by
    ext j
    simp [inj.eq_iff]
  rw [extended,eq]

/-- Disjoint connected sets B q, extended by disjoint arms C j at the
ends of q, are routes between the far ends g (f j) of the arms. -/
theorem extend {F : Family n'} {B : Chord n' → Set V} {C : Fin n' → Set V}
    {f : Fin n' → Fin n} {g : Fin n → V} (inj : Function.Injective f) (hm : Matching F)
    (sub : ∀ q ∈ F, B q ⊆ S) (conn : ∀ q ∈ F, (G.induce (B q)).Connected)
    (dis : ∀ q ∈ F, ∀ r ∈ F, q ≠ r → Disjoint (B q) (B r))
    (off : ∀ q ∈ F, ∀ i, g i ∉ B q)
    (asub : ∀ j, C j ⊆ S) (aconn : ∀ j, (G.induce (C j)).Connected)
    (adis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (gate : ∀ i j, g i ∈ C j ↔ i = f j)
    (hit : ∀ q ∈ F, ∀ j ∈ q, (B q ∩ C j).Nonempty)
    (miss : ∀ q ∈ F, ∀ j ∉ q, Disjoint (B q) (C j)) :
    Ear.Routes G S g (relabel f F) (extended C f B) := by
  constructor
  · intro q' hq'
    obtain ⟨q,hq,rfl⟩ := mem_relabel.mp hq'
    rw [extended_image inj]
    refine ⟨Set.union_subset (sub q hq) (Set.iUnion₂_subset fun j _ => asub j),
      attach (conn q hq) C q (fun j _ => aconn j) (hit q hq),fun i => ?_⟩
    simp only [Set.mem_union,Set.mem_iUnion,gate,Finset.mem_image,exists_prop]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact (off q hq i h).elim
      exact ⟨j,hj,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact .inr ⟨j,hj,rfl⟩
  intro p₁ m₁ p₂ m₂ ne
  obtain ⟨q₁,h₁,rfl⟩ := mem_relabel.mp m₁
  obtain ⟨q₂,h₂,rfl⟩ := mem_relabel.mp m₂
  have ne' : q₁ ≠ q₂ := fun h => ne (congrArg _ h)
  -- Chords of a matching have no common end, so their arms differ.
  have away : ∀ j ∈ q₁, j ∉ q₂ := fun j i₁ i₂ => ne' (hm.unique h₁ h₂ i₁ i₂)
  rw [extended_image inj,extended_image inj]
  simp only [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_iUnion_left,
    Set.disjoint_iUnion_right]
  exact ⟨⟨dis _ h₁ _ h₂ ne',fun j hj => (miss _ h₂ j (away j hj)).symm⟩,
    fun j hj => ⟨miss _ h₁ j fun h => away j h hj,
      fun i hi => adis i j fun eq => away i hi (eq ▸ hj)⟩⟩

end General

section Columns
variable {V : Type*} {P : SimpleGraph V} {n d b c e : ℕ} (U : Channel P n d) {i j : Fin n}

/-- Starting a column later gives a smaller set. -/
theorem private_mono (h : b ≤ c) (i : Fin n) : U.privatePath c e i ⊆ U.privatePath b e i := by
  rintro x (h' | ⟨r,l,t,m⟩)
  · exact .inl h'
  exact .inr ⟨r,h.trans l,t,m⟩

/-- Columns with different starting rows are still disjoint. -/
theorem private_apart (he : 1 ≤ e) (ed : e ≤ d) (ne : i ≠ j) :
    Disjoint (U.privatePath b e i) (U.privatePath c e j) :=
  (U.private_dis (a := 0) he ed ne).mono (private_mono U (Nat.zero_le _) i)
    (private_mono U (Nat.zero_le _) j)

/-- The gate on the first row belongs to the column. -/
theorem private_first (hc : 1 ≤ c) (ce : c < e) (ed : e ≤ d) (i : Fin n) :
    U.stop (c-1) i ∈ U.privatePath c e i :=
  .inr ⟨c,le_rfl,ce,.inl (U.stop_block hc (ce.le.trans ed) i)⟩

/-- Among the last gates, a column contains only its own. -/
theorem private_gate (he : 1 ≤ e) (ed : e ≤ d) :
    U.stop (e-1) j ∈ U.privatePath c e i ↔ j = i := by
  refine ⟨fun h => ?_,fun h => h ▸ .inl rfl⟩
  by_contra ne
  exact Set.disjoint_left.mp (private_apart U (b := c) (c := c) he ed (Ne.symm ne)) h (.inl rfl)

end Columns

variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V} {n d : ℕ}

namespace Active
variable (a : Active E T Z M n d) {D : Column.Rotation a.P} {e : ℕ}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

/-- A column up to row e lies in the region inside that row. -/
theorem arm_region (o : Oriented a.U e l) (ed : e ≤ d) (c : ℕ) (i : Fin n) :
    a.U.privatePath c e i ⊆ l.gated (a.U.stop (e-1)) := by
  rintro x (rfl | ⟨r,_,re,m | m⟩)
  · exact .inr ⟨i,rfl⟩
  · exact .inl fun h => l.free (o.before r re) ((a.U.wheel r).sub _ m) h
  exact .inl fun h => l.free (o.inward ed re i) m h

omit [Fintype V] in
/-- Columns use only edges of the cell. -/
theorem arm_conn {c : ℕ} (ce : c < e) (ed : e ≤ d) (i : Fin n) :
    ((internal E T).induce (a.U.privatePath c e i)).Connected :=
  (a.U.private_conn ce ed i).mono fun _ _ h => a.real h

theorem gate_core (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (he : 1 ≤ e) (ed : e ≤ d) (i : Fin n) : a.U.stop (e-1) i ∈ l.core :=
  l.rim (a.U.stop_rim he ed i)

/-- A route contains a gate, and all edges join vertices of the cell.
So it lies in the cell. -/
theorem route_cell (he : 1 ≤ e) (ed : e ≤ d) {S : Set V} {F : Family n} {B : Chord n → Set V}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (hm : Matching F) (p : Ear.Routes (internal E T) S (a.U.stop (e-1)) F B)
    {q : Chord n} (hq : q ∈ F) : B q ⊆ T := by
  obtain ⟨i,hi⟩ : q.Nonempty := Finset.card_pos.mp (by rw [hm.two q hq]; norm_num)
  exact stay (p.route q hq).conn (((p.route q hq).ends i).mpr hi)
    (a.sub (a.gate_core l he ed i).1) fun _ _ _ _ _ h => h.2.2

end Active

#print axioms stay
#print axioms attach
#print axioms extended_image
#print axioms extend
#print axioms private_apart
#print axioms private_first
#print axioms private_gate
#print axioms Active.arm_region
#print axioms Active.arm_conn
#print axioms Active.gate_core
#print axioms Active.route_cell
end GNRS.Tiles
