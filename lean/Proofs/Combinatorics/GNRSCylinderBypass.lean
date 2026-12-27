import Proofs.Combinatorics.GNRSCylinderSide

/-!
# Two contacts through a single adjacent row

Connect any two chosen blocks through the row on one side,
using only this row and the two original cells of the blocks.
In particular a second pair of distinct columns on the other
row uses disjoint vertices even if the cells have highly
nontrivial internal graphs.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C A B T : Set V}
  {f : Fin p → V} {x y z a b c : V} {i j k : Fin n} {r s : ℕ}

namespace Drum

variable {M : Drum H K f n d} {W U : Wheel H n} {t : ℕ}
open Round
variable [Fintype V] {D₀ : Column.Rotation H} {I : Indexing D₀ W.rim}
  {σ τ : ℤ}

/-- The only permitted cells in a return through row s. -/
def strip (M : Drum H K f n d) (r s : ℕ) (i j : Fin n) :=
  M.level s ∪ (M.cell r i ∪ M.cell r j)

omit [Fintype V] in
lemma strips (M : Drum H K f n d) (hr : r < d) (hs : s < d) (ht : t < d)
    (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) {l : Fin n}
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    Disjoint (M.strip r s i j) (M.strip r t k l) := by
  have u : M.cell r i ∪ M.cell r j ⊆ M.level r :=
    union_subset (M.on_level _ i) (M.on_level _ j)
  have v : M.cell r k ∪ M.cell r l ⊆ M.level r :=
    union_subset (M.on_level _ k) (M.on_level _ l)
  have f := M.apart hs ht st
  have g := (M.apart hs hr rs.symm).mono_right v
  have h := (M.apart hr ht rt).mono_left u
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨f,g⟩,
    disjoint_union_right.mpr ⟨h,disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨M.sep _ hr _ hr _ _ (.inr ik),M.sep _ hr _ hr _ _ (.inr il)⟩,
       disjoint_union_right.mpr ⟨M.sep _ hr _ hr _ _ (.inr jk),M.sep _ hr _ hr _ _ (.inr jl)⟩⟩⟩⟩

lemma Contact.into (h : M.Contact W r s i x A) (w : M.Traces r W)
    (side : AtSide I (M.level s) σ) (sub : M.level s ⊆ T) (inT : M.cell r i ⊆ T) :
    ∃ z ∈ M.level s, Via (I.bank σ) T x z := by
  obtain ⟨z,u,p⟩ := h.hook side
  exact ⟨z,u,p.mono (insert_subset (inT (w i h.endpt))
    (h.sub.trans (union_subset inT ((M.on_level _ i).trans sub))))⟩

theorem Traces.through (w : M.Traces r W) (hr : r < d) (hs : s < d)
    (near : r+1 = s ∨ s+1 = r) (side : AtSide I (M.level s) σ) (i j : Fin n) :
    ∃ x ∈ W.block i, ∃ y ∈ W.block j, Via (I.bank σ) (M.strip r s i j) x y := by
  obtain ⟨x,A,l⟩ := w.contact hr hs near i
  obtain ⟨y,B,u⟩ := w.contact hr hs near j
  have sub : M.level s ⊆ M.strip r s i j := subset_union_left
  obtain ⟨a,h,p⟩ := l.into w side sub (fun _ v => .inr (.inl v))
  obtain ⟨b,m,q⟩ := u.into w side sub (fun _ v => .inr (.inr v))
  have middle := Via.along (side.connected (M.row_conn W.count hs)) sub h m
  exact ⟨x,l.endpt,y,u.endpt,(p.trans middle).trans q.symm⟩

omit [Fintype V] in
theorem four {l : Fin n} {e : V} (a : i < j) (b : j < k) (c : k < l)
    (xi : x ∈ W.block i) (yj : y ∈ W.block j) (zk : z ∈ W.block k) (el : e ∈ W.block l) :
    [x,y,z,e] <+ W.rim := by
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp (W.listed.mpr ⟨_,xi⟩)
  obtain ⟨v,rfl⟩ := List.mem_iff_get.mp (W.listed.mpr ⟨_,yj⟩)
  obtain ⟨w,rfl⟩ := List.mem_iff_get.mp (W.listed.mpr ⟨_,zk⟩)
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp (W.listed.mpr ⟨_,el⟩)
  exact (Ear.four_indices W.neat).mpr
    ⟨(Ear.pair_indices W.neat).mp (W.before a xi yj),
      (Ear.pair_indices W.neat).mp (W.before b yj zk),
      (Ear.pair_indices W.neat).mp (W.before c zk el)⟩


#print axioms strip
#print axioms strips
#print axioms Contact.into
#print axioms Traces.through
#print axioms four

end Drum
end GNRS.Flat
