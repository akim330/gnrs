module

public import Proofs.Combinatorics.GNRSTilesFive

/-!
# Four boundary intervals and a cross cannot coexist with a pole

An alternating pair is first trimmed so that the two connecting
links have no interior boundary points. Augment the first and
second boundary branches by their link interiors. No points are
taken from the third or fourth boundary branches.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}
variable {A B C D E P Q R : Set V}

theorem obstruction (excluded : Trace.TwoExcluded G) (spoke : ∀ x ∈ R, G.Adj e x)
    (off : e ∉ S) (cross : Cross G S R a b c d P Q)
    (ra : A ⊆ R) (rb : B ⊆ R) (rc : C ⊆ R) (rd : D ⊆ R)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D)
    (ca : (G.induce A).Connected) (cb : (G.induce B).Connected)
    (cc : (G.induce C).Connected) (cd : (G.induce D).Connected)
    (ab : Joint G A B) (bc : Joint G B C) (cd' : Joint G C D) (da : Joint G D A)
    (ac : Disjoint A C) (bd : Disjoint B D) : False := by
  obtain ⟨U,cu,au,us,x,hx,cx⟩ := grow cross.ac cross.first ha ca
  obtain ⟨W,cw,bw,ws,y,hy,dy⟩ := grow cross.bd cross.second hb cb
  have sep : Disjoint U W := by
    have left := avoids us rb ab.disjoint
    have right := avoids ws ra ab.disjoint.symm
    apply Set.disjoint_left.mpr
    intro z hz h
    exact Set.disjoint_left.mp cross.apart
      ((us hz).resolve_left (Set.disjoint_left.mp right h)).1
      ((ws h).resolve_left (Set.disjoint_left.mp left hz)).1
  have away : e ∉ R := fun h => (spoke _ h).ne rfl
  have eu : e ∉ U := fun h =>
    (us h).elim (fun m => away (ra m)) (fun m => off (cross.left m.1))
  have ew : e ∉ W := fun h =>
    (ws h).elim (fun m => away (rb m)) (fun m => off (cross.right m.1))
  exact five excluded cu cw cc cd
    ⟨sep,ab.touch.mono au bw⟩
    ⟨avoids us rc ac,x,hx,c,hc,cx.symm⟩
    ⟨avoids us rd da.disjoint.symm,da.touch.symm.mono au Set.Subset.rfl⟩
    ⟨avoids ws rc bc.disjoint,bc.touch.mono bw Set.Subset.rfl⟩
    ⟨avoids ws rd bd,y,hy,d,hd,dy.symm⟩ cd'
    (pole eu (au ha) (spoke _ (ra ha))) (pole ew (bw hb) (spoke _ (rb hb)))
    (pole (fun h => away (rc h)) hc (spoke _ (rc hc)))
    (pole (fun h => away (rd h)) hd (spoke _ (rd hd)))

end GNRS.Tiles
