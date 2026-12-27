import Proofs.Combinatorics.GNRSDepthRename

/-!
# A fan closing a circular boundary

For each dart x to y of a boundary, use the triangle with vertices
p, y, x in that order. Its side y to x opposes the boundary, and
the other two sides run along spokes. This establishes the result
on any vertex type containing a fresh pole.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

open Disc
variable {L : List A} {x y z : A}


/-- The fan, with a consistent orientation on its triangles. -/
def fan (p : A) (L : List A) : Set (List A) :=
  (fun t : A × A => [p,t.2,t.1]) '' {t : A × A | Next L t.1 t.2}

namespace Fan
variable {p u v : A} (nd : L.Nodup) (long : 3 ≤ L.length) (off : p ∉ L)

theorem mem (h : Next L x y) : [p,y,x] ∈ fan p L := ⟨(x,y),h,rfl⟩

theorem triangle (h : Next [p,y,x] u v) : u = p ∧ v = y ∨ u = y ∧ v = x ∨ u = x ∧ v = p := by
  obtain ⟨t,e⟩ := h
  obtain ⟨n,hn,f⟩ := List.isRotated_iff_mod.mp e
  have lt : n ≤ 3 := hn
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · change [p,y,x] = u :: v :: t at f
    simp only [List.cons.injEq] at f
    exact .inl ⟨f.1.symm,f.2.1.symm⟩
  · change [y,x,p] = u :: v :: t at f
    simp only [List.cons.injEq] at f
    exact .inr (.inl ⟨f.1.symm,f.2.1.symm⟩)
  · change [x,p,y] = u :: v :: t at f
    simp only [List.cons.injEq] at f
    exact .inr (.inr ⟨f.1.symm,f.2.1.symm⟩)
  · rw [show 3 = [p,y,x].length from rfl,List.rotate_length] at f
    simp only [List.cons.injEq] at f
    exact .inl ⟨f.1.symm,f.2.1.symm⟩

theorem first (p x y : A) : Next [p,y,x] p y := Next.open_arc [] [x] _ _
theorem second (p x y : A) : Next [p,y,x] y x := Next.open_arc [p] [] _ _
theorem last (p x y : A) : Next [p,y,x] x p := Next.close_arc [y] _ _

include long in
theorem uses : Uses (fan p L) x y ↔ Next L y x ∨ x = p ∧ y ∈ L ∨ x ∈ L ∧ y = p := by
  constructor
  · rintro ⟨_,⟨⟨u,v⟩,h,rfl⟩,e⟩
    change Next L u v at h
    rcases triangle e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,h.right⟩)
    · exact .inl h
    · exact .inr (.inr ⟨h.left,rfl⟩)
  rintro (h | ⟨rfl,h⟩ | ⟨h,rfl⟩)
  · exact ⟨_,mem h,second _ _ _⟩
  · obtain ⟨u,hu⟩ := Next.incoming (by omega) h
    exact ⟨_,mem hu,first _ _ _⟩
  obtain ⟨v,hv⟩ := Next.out (by omega) h
  exact ⟨_,mem hv,last _ _ _⟩

include nd off in
theorem simple (h : Next L x y) : [p,y,x].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or]
  exact ⟨⟨fun e => off (e ▸ h.right),fun e => off (e ▸ h.left)⟩,
    (h.ne nd).symm,(by simp),(by simp)⟩

include nd off in
theorem unique (h : Next L x y) (k : Next L u v) {a b : A}
    (s : Next [p,y,x] a b) (t : Next [p,v,u] a b) : [p,y,x] = [p,v,u] := by
  have xp : p ≠ x := fun e => off (e ▸ h.left)
  have yp : p ≠ y := fun e => off (e ▸ h.right)
  have up : p ≠ u := fun e => off (e ▸ k.left)
  have vp : p ≠ v := fun e => off (e ▸ k.right)
  rcases triangle s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases triangle t with ⟨_,eq⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · subst v
      rw [h.pred k nd]
    · exact (vp bad).elim
    exact (up bad).elim
  · rcases triangle t with ⟨bad,_⟩ | ⟨rfl,rfl⟩ | ⟨_,bad⟩
    · exact (yp bad.symm).elim
    · rfl
    exact (xp bad.symm).elim
  rcases triangle t with ⟨bad,_⟩ | ⟨_,bad⟩ | ⟨eq,_⟩
  · exact (xp bad.symm).elim
  · exact (up bad).elim
  subst u
  rw [h.succ k nd]

#print axioms fan
#print axioms mem
#print axioms triangle
#print axioms first
#print axioms second
#print axioms last
#print axioms uses
#print axioms simple
#print axioms unique

end Fan
end GNRS.Depth
