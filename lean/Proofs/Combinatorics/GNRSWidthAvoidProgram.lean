module

public import Proofs.Combinatorics.GNRSWidthAvoidAction
public import Proofs.Combinatorics.GNRSWidthExtract

/-!
# Realizing every run and temporary comparison on the recording tree

Join the child procedures at the current recording bag. Both tested
points begin with fixed columns even after these joins. Narrow to the
incoming recording station and execute the local launches. The source
of a continuing run is found along the original tree, whose parent
relation equals the one on the recording tree.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open Assembly SimpleGraph Problem Avoid Branch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k r R : ℕ}
  {l : V → V → ℝ} {T : Decomposition G n} {a : ℝ} {h : V → ℝ}
  (P : Display T l h k a)
  (C : Setup k (perScale k a) r (coverBound k) (unit k a) (orderUnit k a))

/-- Realize the entire common-bag schedule with the supplied slot
budget. The last step transfers all earned tests to one averaged law. -/
theorem pair_engine (budget : R+1 ≤ r) : P.PairEngine C.a C.slots R := by
  let _ := P.metric
  intro active size spec Q free
  obtain ⟨U⟩ := room P.H
  let localData (i : Fin (n+1)) : Plot (Option ℤ) C U → Plot (Option ℤ) C U → Prop :=
    Action T (distance G l) (active i) (P.record (T.input i)) (Q i) i
  have rules : Rules P.tree localData := by
    intro b A face
    have within : T.input b ⊆ T.bag b := by
      unfold Decomposition.input
      split
      · exact Set.empty_subset _
      · exact Set.inter_subset_left
    have sub : P.record (T.input b) ⊆ A.face := by rw [face]; exact P.record_mono within
    have limit := (Nat.add_le_add_right (size b) 1).trans budget
    obtain ⟨F,whole,station,pass,data⟩ :=
      act T (distance G l) b A (active b) limit sub (P.station within) (Q b) (free b)
    exact ⟨F,whole,fun _ => station.trans (P.input b).symm,pass,data⟩
  obtain ⟨F,A,ok⟩ := Branch.solve rules
  obtain ⟨L,good,test⟩ := P.extract (C := C) ok
  have glue (i) (ne : i ≠ 0) : (F i).Embeds (A (T.parent i)) :=
    (ok _).raw.keep i (child_iff.mpr ⟨ne,rfl⟩)
  have fixed (i e) (x : V) (hx : x ∈ T.bag i) : (A i).Fixed e (.inl x) :=
    (A i).face_fixed e (by rw [(ok i).raw.face]; exact P.true_mem.mpr hx)
  refine ⟨L,good,?_⟩
  intro i e live b x hx y hy s p pos small bound
  have margin : s ≤ U.size := by
    rw [← P.D_true x y] at small
    exact small.trans (U.diam _ _)
  apply test b
  exact follow (Q := Q) (B := fun i => P.record (T.input i))
    spec (fun j => (ok j).schedule) glue (mem_names.mpr live)
    (fixed i e x hx) (fixed i e y hy) pos margin bound

end GNRS.Width.Display
