import Proofs.Combinatorics.GNRSBendSurfaceBlocks

/-!
# Orienting selected patterns in a common coordinate order

A rotated crosscap may exchange its two blocks. A handle has
four blocks. Rotating past the first block exchanges the roles
of the two rows and reverses the old first row. Two or three
such changes account for the other possible starts.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

/-- The two blocks of a reversed row after the new cut.
We do not yet prescribe which block is read first. -/
structure Strand (M : Family n) (o : Fin n) (p : ℕ) where
  x : Fin p → Fin n
  y : Fin p → Fin n
  chord : ∀ i, ({x i,y i} : Chord n) ∈ M
  first : StrictMono (clock o ∘ x)
  last : StrictAnti (clock o ∘ y)

/-- Exchange the blocks while keeping the first increasing. -/
def Strand.flip (S : Strand M o p) : Strand M o p where
  x i := S.y i.rev
  y i := S.x i.rev
  chord i := by rw [Finset.pair_comm]; exact S.chord _
  first _ _ h := S.last (Fin.rev_lt_rev.mpr h)
  last _ _ h := S.first (Fin.rev_lt_rev.mpr h)

/-- The local order now agrees with the desired global order. -/
def HandleAt (M : Family n) (o : Fin n) (p : ℕ) :=
  ∃ A B : Strand M o p, Before o A.x B.x ∧ Before o B.x A.y ∧ Before o A.y B.y

theorem orient_crosscap (o : Fin n) (h : Crosscap M k) (wide : 2*p ≤ k) :
    ∃ A : Row M o p, A.Up := by
  obtain ⟨u,A,up⟩ := h
  obtain ⟨f,inc,hx,hy⟩ := halve_row o A (.inl up) wide
  have xx := hx.mono (A.first.comp inc)
  have yy := hy.mono ((show StrictMono (clock u ∘ A.y) from up).comp inc)
  have xy : Before u (A.x ∘ f) (A.y ∘ f) := fun i j => A.apart _ _
  rcases hx with e|l
  · rcases hy with a|b
    · exact ⟨⟨_,_,fun i => A.chord (f i),xx,xy.rotate_early a⟩,yy⟩
    exact ⟨⟨A.y ∘ f,A.x ∘ f,fun i => by rw [Finset.pair_comm]; exact A.chord (f i),
      yy,b.before e⟩,xx⟩
  exact ⟨⟨_,_,fun i => A.chord (f i),xx,xy.rotate_late l⟩,yy⟩

/-- The four cyclic shifts of two interleaved strands. -/
theorem turn (A B : Strand M o p)
    (xx : Before u A.x B.x) (xy : Before u B.x A.y) (yy : Before u A.y B.y)
    (ax : Whole u o A.x) (bx : Whole u o B.x) (ay : Whole u o A.y) (by' : Whole u o B.y) :
    HandleAt M o p := by
  rcases ax with ax|ax
  case inr =>
    exact ⟨A,B,xx.rotate_late ax,xy.rotate_late (xx.late ax),
      yy.rotate_late (xy.late (xx.late ax))⟩
  rcases bx with bx|bx
  case inr =>
    have ay := xy.late bx
    exact ⟨B,A.flip,fun i j => xy.rotate_late bx i j.rev,
      fun i j => yy.rotate_late ay i.rev j,fun i j => (yy.late ay).before ax i j.rev⟩
  rcases ay with ay|ay
  case inr =>
    exact ⟨A.flip,B.flip,fun i j => yy.rotate_late ay i.rev j.rev,
      fun i j => (yy.late ay).before ax i.rev j.rev,fun i j => xx.rotate_early bx i.rev j.rev⟩
  rcases by' with by'|by'
  · exact ⟨A,B,xx.rotate_early bx,xy.rotate_early ay,yy.rotate_early by'⟩
  exact ⟨B.flip,A,fun i j => by'.before ax i.rev j,
    fun i j => xx.rotate_early bx i j.rev,fun i j => xy.rotate_early ay i.rev j⟩

theorem orient_handle (o : Fin n) (h : Handle M k) (wide : 2*p ≤ k) :
    HandleAt M o p := by
  obtain ⟨u,A,B,da,db,xx,xy,yy⟩ := h
  obtain ⟨f,fi,ax,ay⟩ := halve_row o A (.inr da) wide
  obtain ⟨g,gi,bx,by'⟩ := halve_row o B (.inr db) wide
  let S : Strand M o p :=
    ⟨A.x ∘ f,A.y ∘ f,fun i => A.chord (f i),ax.mono (A.first.comp fi),
      ay.anti (fun _ _ h => da (fi h))⟩
  let T : Strand M o p :=
    ⟨B.x ∘ g,B.y ∘ g,fun i => B.chord (g i),bx.mono (B.first.comp gi),
      by'.anti (fun _ _ h => db (gi h))⟩
  exact turn S T (fun i j => xx (f i) (g j)) (fun i j => xy (g i) (f j))
    (fun i j => yy (f i) (g j)) ax bx ay by'

#print axioms Strand
#print axioms Strand.flip
#print axioms HandleAt
#print axioms orient_crosscap
#print axioms turn
#print axioms orient_handle

end Surface
end GNRS.Bend
