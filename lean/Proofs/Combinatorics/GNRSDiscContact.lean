module

public import Proofs.Combinatorics.GNRSDiscSide
public import Mathlib.Tactic.FinCases

/-!
# Three marked points on the chord and a terminal contact

If an interior linking the outer two marks touches a terminal branch
from the middle mark, those two path segments and the terminal branch
are the three arms of a tripod. Its centers are the middle mark and
the linking interior.
-/

@[expose] public section

noncomputable section
namespace GNRS.Disc.Side
open SimpleGraph Set List

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S D A B : Set V} {a c x y z t : V}
  {L P O : List V}

lemma no_contact (h : Side G S L a c P O D) (order : [x,y,z] <+ P)
    (sa : A ⊆ D) (sb : B ⊆ D) (body : Body G x z A) (cb : (G.induce B).Connected)
    (sep : Disjoint A B) (yb : ∃ v ∈ B, G.Adj y v) (bt : t ∈ B) (ot : t ∈ O)
    (e : Touch G A B) : False := by
  obtain ⟨U,W,p,yu,yw⟩ := h.chord.toLine.three order
  have hy : {y} ⊆ nodes P := singleton_subset_iff.mpr (order.subset (by simp))
  have su : U ⊆ nodes P := p.left.trans sdiff_subset
  have sw : W ⊆ nodes P := p.right.trans sdiff_subset
  have ua : Touch G A U := by
    obtain ⟨v,hv,ev⟩ := body.left
    exact ⟨v,hv,x,p.lx,ev.symm⟩
  have wa : Touch G A W := by
    obtain ⟨v,hv,ev⟩ := body.right
    exact ⟨v,hv,z,p.rz,ev.symm⟩
  let C : Fin 3 → Set V := Fin.cases U (Fin.cases W (fun _ => B))
  have trip : Tripod G S (nodes L) {y} A C := by
    refine ⟨hy.trans h.path, sa.trans (h.outside.trans sdiff_subset), point _ _, body.conn,
      h.off.mono hy sa, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact su.trans h.path
      · exact sw.trans h.path
      · exact sb.trans (h.outside.trans sdiff_subset)
    · intro i
      fin_cases i
      · exact p.ca
      · exact p.cb
      · exact cb
    · intro i j ne
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact p.apart
      · exact h.off.mono su sb
      · exact p.apart.symm
      · exact (ne rfl).elim
      · exact h.off.mono sw sb
      · exact h.off.symm.mono sb su
      · exact h.off.symm.mono sb sw
      · exact (ne rfl).elim
    · intro i
      fin_cases i
      · exact Set.disjoint_singleton_left.mpr fun k => (p.left k).2 rfl
      · exact Set.disjoint_singleton_left.mpr fun k => (p.right k).2 rfl
      · exact h.off.mono hy sb
    · intro i
      fin_cases i
      · exact h.off.symm.mono sa su
      · exact h.off.symm.mono sa sw
      · exact sep
    · intro i
      fin_cases i
      · exact yu
      · exact yw
      · exact ⟨y, rfl, yb⟩
    · intro i
      fin_cases i
      · exact ua
      · exact wa
      · exact e
    · intro i
      fin_cases i
      · exact ⟨a,p.la,h.order.subset (by simp)⟩
      · exact ⟨c,p.rc,h.order.subset (by simp)⟩
      · exact ⟨t,bt,h.order.subset (by simp [ot])⟩
  exact trip.impossible h.clear h.distinct h.robust
end GNRS.Disc.Side
