import Proofs.Combinatorics.GNRSCylinderBypass

/-!
# Jordan separation forces genuine nesting in a cylindrical grid

If the two adjacent rows were on the same side of a traced cycle,
one could join blocks 0 and 2 through the preceding row and 1
and 3 through the next. These two paths are disjoint, including
their portions inside the middle row. Propagate the resulting
opposite signs to every earlier and every later row by adjacency.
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

namespace Traces

variable (w : M.Traces r W)
include w

lemma sign (hr : r < d) (hs : s < d) (near : r+1 = s ∨ s+1 = r)
    (side : AtSide I (M.level s) σ) : σ = 1 ∨ σ = -1 := by
  obtain ⟨_,_,h⟩ := w.contact hr hs near ⟨0,by have := W.count; omega⟩
  exact h.sign side

lemma different (hs : s+1 = r) (ht : r+1 = t) (hd : t < d)
    (e : AtSide I (M.level s) σ) (f' : AtSide I (M.level t) σ) : False := by
  have n4 := W.count
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  have ij : i < j := Fin.mk_lt_mk.mpr (by decide)
  have jk : j < k := Fin.mk_lt_mk.mpr (by decide)
  have kl : k < l := Fin.mk_lt_mk.mpr (by decide)
  obtain ⟨x,xi,y,yk,A,sa,ca,xa,ya⟩ := w.through (by omega) (by omega) (.inr hs) e i k
  obtain ⟨z,zj,v,vl,B,sb,cb,zb,vb⟩ := w.through (by omega) hd (.inl ht) f' j l
  have dis := M.strips (r := r) (s := s) (t := t) (by omega) (by omega) hd
    (by omega) (by omega) (by omega) ij.ne (ij.trans (jk.trans kl)).ne jk.ne' kl.ne
  have nz := w.sign (by omega) hd (.inl ht) f'
  exact I.clear W.circuit (by omega : σ ≠ 0) (four ij jk kl xi zj yk vl)
    ⟨A,B,subset_univ _,subset_univ _,ca,cb,dis.mono sa sb,xa,ya,zb,vb⟩

lemma next_side (hr : r < d) (ht : t < d) (hs : s < d) (off : t ≠ r)
    (near : s+1 = t ∨ t+1 = s) (e : AtSide I (M.level s) σ) :
    AtSide I (M.level t) σ := by
  obtain ⟨x,hx,y,hy,xy⟩ :=
    M.consecutive hs ht near ⟨0,by have := W.count; omega⟩
  have dis := (M.apart ht hr off).mono_right w.on_level
  have u := M.on_level _ _ hy
  have v := e x (M.on_level _ _ hx)
  have t' := (I.contact xy (Set.disjoint_left.mp dis u)).trans ((I.away v.1 y).trans v.2)
  exact fun _ m => ⟨Set.disjoint_left.mp dis m,(I.along (M.row_conn W.count ht) dis u m).trans t'⟩

/-- Every row strictly before the chosen one has the first sign.
Every row strictly after it has the opposite sign. -/
theorem nested (I : Indexing D₀ W.rim) (hr : 0 < r) (hd : r+1 < d) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∀ s < r, AtSide I (M.level s) σ) ∧
      (∀ t, r < t → t < d → AtSide I (M.level t) (-σ)) := by
  obtain ⟨σ,u⟩ := AtSide.exists_side I (M.row_conn W.count (show r-1 < d by omega))
    ((M.apart (by omega) (show r < d by omega) (by omega)).mono_right w.on_level)
  obtain ⟨τ,v⟩ := AtSide.exists_side I (M.row_conn W.count hd)
    ((M.apart hd (show r < d by omega) (by omega)).mono_right w.on_level)
  have a := w.sign (by omega) (by omega) (.inr (by omega)) u
  have b := w.sign (by omega) hd (.inl rfl) v
  have ne : σ ≠ τ := fun eq => w.different (by omega) rfl hd u (eq.symm ▸ v)
  have eq : τ = -σ := by omega
  subst τ
  refine ⟨σ,a,?_,?_⟩
  · intro s us
    induction h : r-1-s using Nat.strong_induction_on generalizing s with
    | ind m ih =>
      by_cases last : s = r-1
      · exact last.symm ▸ u
      have prev := ih (r-1-(s+1)) (by omega) (s+1) (by omega) rfl
      exact w.next_side (by omega) (by omega) (by omega) (by omega) (.inr rfl) prev
  intro t rt td
  induction t,rt using Nat.le_induction with
  | base => exact v
  | succ t lt ih =>
    exact w.next_side (by omega) td (by omega) (by omega) (.inl rfl) (ih (by omega))


#print axioms sign
#print axioms different
#print axioms next_side
#print axioms nested

end Traces
end Drum
end GNRS.Flat
