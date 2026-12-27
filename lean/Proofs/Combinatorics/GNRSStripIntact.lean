import Proofs.Combinatorics.GNRSStripProtected

/-!
# A strip containing every middle transaction bar

After apex deletion and the permitted small compression, the trace
of each bar strictly between the two cut columns is connected. Its
only patch boundary contacts are its original pins, and it misses
the two exposed flanks. Thus the strip may be used again at an
arbitrarily prescribed number of interior columns.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {S R Z A T : Set V} {p w h k n : ℕ}
    {M : Belt G S p w h k} {m : Marks M R} {a b : ℕ} {i : Fin n}
    {U : Blocks w n} {d : Corners V} {X Y : List V} {F : Set (List V)}

def Marks.Intact (m : Marks M R) (a b : ℕ) (d : Corners V) (Z A T : Set V)
    (X Y : List V) : Prop :=
  ∀ j, a < j → j < b →
    Thread (torso G ((S \ Z) \ A)) T (nodes (d.patch X Y))
      (m.pin true j) (m.pin false j) (nodes (m.bar j) ∩ T) ∧
      Disjoint (d.fronts X Y) (nodes (m.bar j) ∩ T)

/-- The positions of the two chosen cut columns determine which
connection traces are preserved. -/
theorem Marks.intact_piece [Finite V] (m : Marks M R) (q : M.Quiet U Z i)
    (z : Position U i a b) (l : Label m (U.left i-1) a b (U.right i+1) d)
    (clear : Clear G (M.area U i Z) (m.rim (U.left i-1) (U.right i+1+1))) :
    ∃ A T X Y F, Piece G (S \ Z) (M.area U i Z) d A T X Y F ∧ m.Intact a b d Z A T X Y := by
  let J := {j : ℕ // a < j ∧ j < b}
  have lim := z.limits
  have arm (j : J) : Thread G (M.area U i Z) (nodes d.rim) (m.pin true j.val)
      (m.pin false j.val) (nodes (m.bar j.val)) := by
    have t := l.seeds (j := j.val) (by have := j.property; omega)
      (by have := j.property; omega)
    exact {t with sub := t.sub.trans q.has}
  have right (j : J) : Disjoint (nodes (m.bar b)) (nodes (m.bar j.val)) :=
    m.bar_dis (by omega) (by have := j.property; omega) j.property.2.ne.symm
  have left (j : J) : Disjoint (nodes (m.bar a)) (nodes (m.bar j.val)) :=
    m.bar_dis (by omega) (by have := j.property; omega) j.property.1.ne
  have v := l.window z
  have u := clear.rotated l.rim.symm
  obtain ⟨A,T,X,Y,F,e,g⟩ := (v.wall_in q).preserve (domain_sub _ _ _ _ _)
    (v.inside.trans q.has) v.nd u (v.safe q u) arm
    (fun j => (l.inner j.property.1 j.property.2).1) right left
  exact ⟨A,T,X,Y,F,e,fun j lo hi => g ⟨j,lo,hi⟩⟩

/-- Forget the supporting window once the trace and all old
boundary contacts have been recovered. -/
theorem Marks.intact [Finite V] (m : Marks M R) (q : M.Quiet U Z i)
    (z : Position U i a b) (l : Label m (U.left i-1) a b (U.right i+1) d)
    (clear : Clear G (M.area U i Z) (m.rim (U.left i-1) (U.right i+1+1))) :
    ∃ A T X Y F, Insert G S R Z d A T X Y F ∧ m.Intact a b d Z A T X Y := by
  obtain ⟨A,T,X,Y,F,e,g⟩ := m.intact_piece q z l clear
  exact ⟨A,T,X,Y,F,e.insert q l,g⟩

namespace Insert
variable (e : Insert G S R Z d A T X Y F)
include e

/-- Reinstate paid vertices as isolated labels. -/
theorem paid_small [Finite V] :
    Small (Steiner.internal G (S \ Z)) S (A ∪ (Z ∩ S)) := by
  intro P sub conn
  have ps : P ⊆ (S \ Z) \ A := by
    intro x hx
    obtain ⟨h,n⟩ := sub hx
    exact ⟨⟨h,fun t => n (.inr ⟨t,h⟩)⟩,fun t => n (.inl t)⟩
  have few : ports (Steiner.internal G (S \ Z)) (A ∪ (Z ∩ S)) P ⊆ ports G A P := by
    rintro x ⟨m,y,h,edge⟩
    exact ⟨m.resolve_right (fun t => edge.2.1.2 t.1),y,h,edge.1⟩
  have mono : (Steiner.internal G (S \ Z)).induce P ≤ G.induce P := fun _ _ a => a.1
  exact (Set.ncard_le_ncard few).trans (e.small P ps (conn.mono mono))

/-- The reinstatement introduces no new edges at any live vertex
of the patch. This is the graph interface for surface insertion. -/
theorem paid_fit :
    Depth.Surface.BanksFit (A ∪ (Z ∩ S)) T (Z ∩ S) (d.fronts X Y)
      (torso (Steiner.internal G (S \ Z)) (S \ (A ∪ (Z ∩ S))))
      (torso G ((S \ Z) \ A)) := by
  have sub : S \ (A ∪ (Z ∩ S)) ⊆ (S \ Z) \ A := by
    rintro x ⟨h,n⟩
    exact ⟨⟨h,fun t => n (.inr ⟨t,h⟩)⟩,fun t => n (.inl t)⟩
  have lift : torso (Steiner.internal G (S \ Z)) (S \ (A ∪ (Z ∩ S))) ≤
      torso G ((S \ Z) \ A) := by
    rintro x y ⟨ne,edge|⟨P,p,c,⟨s,m,u⟩,⟨t,h,v⟩⟩⟩
    · exact torso_edge _ edge.1
    have mono : (Steiner.internal G (S \ Z)).induce P ≤ G.induce P := fun _ _ a => a.1
    exact ⟨ne,.inr ⟨P,p.trans sub,c.mono mono,⟨s,m,u.1⟩,⟨t,h,v.1⟩⟩⟩
  exact ⟨subset_union_right,fun _ _ _ _ a => lift a,
    fun x hx y hy a => e.fit.exit x hx y hy (lift a)⟩

end Insert

#print axioms Marks.Intact
#print axioms Marks.intact_piece
#print axioms Marks.intact
#print axioms Insert.paid_small
#print axioms Insert.paid_fit
end GNRS.Strip
