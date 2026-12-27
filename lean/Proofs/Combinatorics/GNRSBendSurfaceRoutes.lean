import Proofs.Combinatorics.GNRSBendSurfaceLanes

/-!
# Connected, disjoint routes in the host graph

Realize each trace by taking the union of all its cells. For a
moving branch the chord connects its two bends. For disjointness
we need only the coordinate statement already proved.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

variable (A : Annulus G M q)

namespace Jump

theorem incoming (hc : clock o c ≤ clock o x) (hi : i ≤ 2*q) :
    (G.induce (tiles A o (Inward (clock o c) (clock o x) i))).Connected := by
  have eq : tiles A o (Inward (clock o c) (clock o x) i) =
      lane A o c x i ∪ shaft A x i := by
    ext v
    constructor
    · rintro ⟨z,r,⟨l,h,b,e|e⟩,g⟩
      · exact .inl ⟨z,l,h,e ▸ g⟩
      exact .inr ⟨r,b,clock_injective o e ▸ g⟩
    rintro (⟨z,l,h,g⟩|⟨r,h,g⟩)
    · exact ⟨z,i,⟨l,h,le_rfl,.inl rfl⟩,g⟩
    exact ⟨x,r,⟨hc,le_rfl,h,.inr rfl⟩,g⟩
  rw [eq]
  exact overlap A (x:=x) (lane_conn A hc hi) (shaft_conn A x hi) hi
    (fun _ h => ⟨x,hc,le_rfl,h⟩) (fun _ h => ⟨i,le_rfl,h⟩)

theorem outgoing (hd : clock o y ≤ clock o d) (hi : i ≤ 2*q) :
    (G.induce (tiles A o (Outward (clock o y) (clock o d) i))).Connected := by
  have eq : tiles A o (Outward (clock o y) (clock o d) i) =
      lane A o y d i ∪ shaft A y i := by
    ext v
    constructor
    · rintro ⟨z,r,⟨l,h,b,e|e⟩,g⟩
      · exact .inl ⟨z,l,h,e ▸ g⟩
      exact .inr ⟨r,b,clock_injective o e ▸ g⟩
    rintro (⟨z,l,h,g⟩|⟨r,h,g⟩)
    · exact ⟨z,i,⟨l,h,le_rfl,.inl rfl⟩,g⟩
    exact ⟨y,r,⟨le_rfl,hd,h,.inr rfl⟩,g⟩
  rw [eq]
  exact overlap A (x:=y) (lane_conn A hd hi) (shaft_conn A y hi) hi
    (fun _ h => ⟨y,le_rfl,hd,h⟩) (fun _ h => ⟨i,le_rfl,h⟩)

variable (J : Jump M o c d k σ)

theorem connected (hi : i < p) (hk : k ≤ p) (depth : p ≤ 2*q) :
    (G.induce (tiles A o (J.Uses i))).Connected := by
  rcases lt_or_ge i k with m|m
  · have eq : tiles A o (J.Uses i) =
        tiles A o (Inward (clock o c) (clock o (J.x i)) i) ∪
        tiles A o (Outward (clock o (J.y i)) (clock o d) (σ i)) := by
      ext v
      constructor
      · rintro ⟨z,r,b,g⟩
        rcases (b.resolve_right (fun h => m.not_ge h.1)).2 with u|u
        · exact .inl ⟨z,r,u,g⟩
        exact .inr ⟨z,r,u,g⟩
      rintro (⟨z,r,b,g⟩|⟨z,r,b,g⟩)
      · exact ⟨z,r,.inl ⟨m,.inl b⟩,g⟩
      exact ⟨z,r,.inl ⟨m,.inr b⟩,g⟩
    rw [eq]
    have hx := (J.first i m).le
    have hy := J.last i m
    exact join (incoming A hx (hi.le.trans depth))
      (outgoing A hy ((J.bounded i hi hk).le.trans depth))
      ((A.chord (J.chord i m)).mono
        (fun _ h => ⟨J.x i,0,⟨hx,le_rfl,Nat.zero_le _,.inr rfl⟩,h⟩)
        (fun _ h => ⟨J.y i,0,⟨le_rfl,hy,Nat.zero_le _,.inr rfl⟩,h⟩))
  have eq : tiles A o (J.Uses i) = lane A o c d i := by
    ext v
    constructor
    · rintro ⟨z,r,b,g⟩
      obtain ⟨l,h,e⟩ := (b.resolve_left (fun u => (not_lt_of_ge m) u.1)).2
      exact ⟨z,l,h,e ▸ g⟩
    rintro ⟨z,l,h,g⟩
    exact ⟨z,i,.inr ⟨m,l,h,rfl⟩,g⟩
  rw [eq]
  exact lane_conn A J.room.le (hi.le.trans depth)

theorem disjoint (hi : i < p) (hj : j < p) (ne : i ≠ j) (hk : k ≤ p) (depth : p ≤ 2*q) :
    Disjoint (tiles A o (J.Uses i)) (tiles A o (J.Uses j)) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨x,r,b,h⟩ ⟨y,s,a,g⟩
  apply Set.disjoint_left.mp (A.dis ((J.below b hi hk).le.trans depth)
    ((J.below a hj hk).le.trans depth) ?_) h g
  by_cases eq : x = y
  · subst y
    right
    rintro rfl
    exact ne (J.unique b a)
  exact .inl eq

#print axioms incoming
#print axioms outgoing
#print axioms connected
#print axioms disjoint

end Jump
end Surface
end GNRS.Bend
