import Proofs.Combinatorics.GNRSLiftTail
import Proofs.Combinatorics.GNRSSurgeryTarget

/-!
# Pushing a child's pattern out to the parent

A child of a surgery lives in the compressed graph of its parent. First
return its routes to the old graph with the common lift. Then extend
them along the parent's columns to the gates of row e. Lifting adds only
dropped vertices, and the columns and gates are kept. So the routes meet
the columns and gates exactly as they did in the child.

Each new route is covered by the lift of one connected set of the child
and by the child's columns from row s+1. This is all that is needed to
see that it avoids other sets.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E E' G : SimpleGraph V} {M M' : List V}
  {T T' Z Z' K W : Set V} {n d n' d' s e r : ℕ}

/-- Two systems of routes on the same gates can be used together. -/
theorem routes_union {V : Type*} {G : SimpleGraph V} {S : Set V} {g : Fin n → V}
    {M N : Family n} {A B : Chord n → Set V} (hM : Ear.Routes G S g M A)
    (hN : Ear.Routes G S g N B) (dis : ∀ q ∈ M, ∀ t ∈ N, Disjoint (A q) (B t)) :
    Ear.Routes G S g (M ∪ N) (fun q => if q ∈ M then A q else B q) := by
  have right {q} (h : q ∈ M ∪ N) (no : q ∉ M) : q ∈ N := (Finset.mem_union.mp h).resolve_left no
  constructor
  · intro q hq
    split_ifs with h
    · exact hM.route q h
    exact hN.route q (right hq h)
  intro q hq t ht ne
  split_ifs with h k k
  · exact hM.disjoint q h t k ne
  · exact dis q h t (right ht k)
  · exact (dis t k q (right hq h)).symm
  exact hN.disjoint q (right hq h) t (right ht k) ne

/-- The set C is covered by the lift of a connected set of the child,
starting on one of its columns, and by the child's columns. -/
def Covered (a : Active E T Z M n d) (p : Press (internal E T) G T K W) (E' : SimpleGraph V)
    (T' : Set V) (f : Fin n' → Fin n) (s e : ℕ) (C : Set V) : Prop :=
  ∃ A ⊆ T', ((internal E' T').induce A).Connected ∧
    (∃ j, (A ∩ a.U.privatePath (s+1) e (f j)).Nonempty) ∧
    C ⊆ p.lift A ∪ ⋃ j, a.U.privatePath (s+1) e (f j)

omit [Fintype V] in
/-- To avoid a covered set, avoid all lifts and all columns. -/
theorem Covered.avoid {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
    {f : Fin n' → Fin n} {C X : Set V} (c : Covered a p E' T' f s e C)
    (cell : ∀ A ⊆ T', Disjoint X (p.lift A))
    (arms : ∀ j, Disjoint X (a.U.privatePath (s+1) e (f j))) : Disjoint X C := by
  obtain ⟨A,sub,_,_,cov⟩ := c
  exact (Set.disjoint_union_right.mpr
    ⟨cell A sub,Set.disjoint_iUnion_right.mpr arms⟩).mono_right cov

namespace Inside
variable {a : Active E T Z M n d} {a' : Active E' T' Z' M' n' d'} {f : Fin n' → Fin n}
  {D : Column.Rotation a.P} {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {D' : Column.Rotation a'.P}
  {l' : Halo (internal E' T') Z' a'.K (nodes a'.L) D' (a'.U.wheel r).rim}
  {N : Family n'} {B : Chord n' → Set V}

theorem injective (w : Inside a a' f s e G K l) : Function.Injective f := by
  obtain ⟨v,h⟩ := w.order
  exact fun _ _ eq => h.injective (congrArg (clock v) eq)

/-- The child's gate on row r is a gate of the parent. -/
theorem gate (w : Inside a a' f s e G K l) (hr : 1 ≤ r) (rd : r < d') (j : Fin n') :
    a'.U.stop (r-1) j = a.U.stop (s+r-1) (f j) := by
  rw [w.stop (r-1) (by omega) j,Nat.add_sub_assoc hr]

/-- The parent's column from row s+r meets the child's reserve q only
if it starts at an end of q. -/
theorem arm_only (w : Inside a a' f s e G K l) (ed : e ≤ d) (hr : 1 ≤ r) (rd : r < d')
    (o' : Oriented a'.U r l') (hm : Matching N)
    (R : Ear.Routes (internal E' T') (a'.region l') (a'.U.stop (r-1)) N B)
    {q : Chord n'} (hq : q ∈ N) {j : Fin n'} (hj : j ∉ q) :
    Disjoint (B q) (a.U.privatePath (s+r) e (f j)) := by
  have room := w.room
  refine Set.disjoint_left.mpr fun x hx ht => ?_
  rcases (R.route q hq).sub hx with m | ⟨i,rfl⟩
  · exact Set.disjoint_left.mp (w.tail r hr rd D' l' o' j) ht
      ⟨a'.route_cell hr rd.le l' hm R hq hx,m⟩
  -- Otherwise x is a gate, which lies on the column of its own index.
  have hi := ((R.route q hq).ends i).mp hx
  rw [w.gate hr rd] at ht
  by_cases eq : f i = f j
  · exact hj (w.injective eq ▸ hi)
  exact Set.disjoint_left.mp (private_apart a.U (by omega) ed eq)
    (private_first a.U (by omega) (by omega) ed (f i)) ht

/-- Push all routes of the child out to row e of the parent. -/
theorem lift (w : Inside a a' f s e G K l) (p : Press (internal E T) G T K W)
    (o : Oriented a.U e l) (ed : e ≤ d) (hr : 1 ≤ r) (rd : r < d')
    (o' : Oriented a'.U r l') (hm : Matching N)
    (R : Ear.Routes (internal E' T') (a'.region l') (a'.U.stop (r-1)) N B) :
    Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) (relabel f N)
      (extended (fun j => a.U.privatePath (s+r) e (f j)) f fun q => p.lift (B q)) := by
  have room := w.room
  have cell : ∀ q ∈ N, B q ⊆ T' := fun q hq => a'.route_cell hr rd.le l' hm R hq
  have kept : ∀ q ∈ N, B q ⊆ K := fun q hq => (cell q hq).trans w.sub
  have low : ∀ q ∈ N, p.lift (B q) ⊆ l.coreᶜ := by
    intro q hq x hx
    exact w.under ((p.extra _ (kept q hq) hx).imp (fun h => cell q hq h) fun h => h.1)
  have col (j) : a.U.privatePath (s+r) e (f j) ⊆ K :=
    (private_mono a.U (by omega) _).trans (w.columns j)
  refine extend w.injective hm (fun q hq x hx => .inl (low q hq hx))
    (fun q hq => p.conn _ (kept q hq) ((R.route q hq).conn.mono fun _ _ h => w.edges h))
    (fun q hq t ht ne => p.apart _ (kept q hq) _ (kept t ht) (R.disjoint q hq t ht ne))
    (fun q hq i h => low q hq h (a.gate_core l (by omega) ed i))
    (fun j => a.arm_region o ed _ _) (fun j => a.arm_conn (by omega) ed _)
    (fun i j ne => private_apart a.U (by omega) ed fun eq => ne (w.injective eq))
    (fun i j => private_gate a.U (by omega) ed) (fun q hq j hj => ?_)
    fun q hq j hj => p.miss (kept q hq) (col j) (w.arm_only ed hr rd o' hm R hq hj)
  refine ⟨_,p.keep _ (kept q hq) (((R.route q hq).ends j).mpr hj),?_⟩
  rw [w.gate hr rd]
  exact private_first a.U (by omega) (by omega) ed _

/-- A pattern of the child is realized in the parent on the columns f. -/
theorem push (w : Inside a a' f s e G K l) (p : Press (internal E T) G T K W)
    (o : Oriented a.U e l) (ed : e ≤ d) (hr : 1 ≤ r) (rd : r < d') {Q : Family n' → Prop}
    (h : a'.Routed r Q) :
    ∃ (N : Family n') (C : Chord n → Set V), Matching N ∧ Q N ∧
      Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) (relabel f N) C ∧
      ∀ q ∈ relabel f N, Covered a p E' T' f s e (C q) := by
  obtain ⟨D',_,l',o',N,B,hm,hq,R⟩ := h
  refine ⟨N,_,hm,hq,w.lift p o ed hr rd o' hm R,fun q' hq' => ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_relabel.mp hq'
  obtain ⟨j,hj⟩ : q.Nonempty := Finset.card_pos.mp (by rw [hm.two q hq]; norm_num)
  have room := w.room
  refine ⟨B q,a'.route_cell hr rd.le l' hm R hq,(R.route q hq).conn,
    ⟨j,_,((R.route q hq).ends j).mpr hj,?_⟩,?_⟩
  · rw [w.gate hr rd]
    exact private_mono a.U (by omega) _ (private_first a.U (by omega) (by omega) ed _)
  rw [extended_image w.injective]
  refine Set.union_subset_union_right _ (Set.iUnion₂_subset fun i _ => ?_)
  exact (private_mono a.U (by omega) _).trans
    (Set.subset_iUnion (fun j => a.U.privatePath (s+1) e (f j)) i)

end Inside

#print axioms routes_union
#print axioms Covered.avoid
#print axioms Inside.arm_only
#print axioms Inside.lift
#print axioms Inside.push
end GNRS.Tiles
