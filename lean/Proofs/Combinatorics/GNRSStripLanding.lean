import Proofs.Combinatorics.GNRSStripFirst

/-!
# Reaching a selected pin from a protected deleted vertex

Stop a path in the open part of the collar when it first meets
a clean full wheel. Follow that wheel to the first marked vertex,
necessarily on a bar in the second buffer. Its leg can be followed
outward to a pin. The resulting route avoids all other windows'
guard columns and all strictly deeper wheels.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


/-- Admissible planar route vertices for testing a given window. -/
def routeSet (s : Survey U S K a c) (M : Belt G S p w h k) (W : Blocks w q)
    (Z : Set V) (i : Fin q) (t : ℕ) :=
  (s.openSide t ∪ U.band t (c-t)) ∩
    {v | v ∈ M.marks → v ∈ Z ∨ v ∈ (M.layers W).zone 2 i}

/-- All columns up to and including the two spare ones. -/
def Buffered (W : Blocks w q) (i : Fin q) (j : Fin w) :=
  W.near i ≤ j ∧ j ≤ W.far i

/-- A route from x to a buffered pin on a specified bank. -/
structure Landing (s : Survey U S K a c) (m : Marks M R) (W : Blocks w q)
    (Z : Set V) (i : Fin q) (t : ℕ) (x : V) (e : Bool) : Prop where
  access : ∃ o f rev B, Approach s m e o f rev B
  pin : ∃ j, Buffered W i j ∧
    Via s.P (routeSet s M W Z i t) x (m.pin e j.val)

/-- On the circle at t every buffered contact lies on one
of the supplied families of radial paths. -/
def Receives (s : Survey U S K a c) (m : Marks M R) : Prop :=
  ∀ t, a < t → t < c → ∀ j : Fin w, ∀ v ∈ (U.wheel t).rim, v ∈ M.cell j.val k →
    ∃ e o f rev B, Approach s m e o f rev B ∧ v ∈ U.leg t c (f j)

lemma Buffered.whole (M : Belt G S p w h k) {j : Fin w} (b : Buffered W i j) :
    M.cell j.val k ⊆ (M.layers W).zone 2 i := by
  have lim := W.high i
  have u := b.1
  have v := b.2
  have z : (W.near i).val = W.left i - 2 := rfl
  have := M.below
  exact fun _ m => ⟨j.val,j.isLt,k,by omega,m,by omega,by omega,by omega,by omega⟩

lemma Buffered.locate (sy : y ∈ S) (b : y ∈ (M.layers W).zone 2 i) :
    ∃ j, Buffered W i j ∧ y ∈ M.cell j.val k := by
  obtain ⟨j,jw,u,uh,m,r,l,_⟩ := b
  have eq : u = k :=
    by_contra fun ne => Set.disjoint_left.mp (M.outside jw uh ne) sy m
  subst u
  refine ⟨⟨j,jw⟩,⟨?_,?_⟩,m⟩
  · change W.left i-2 ≤ j
    omega
  change j ≤ (W.far i).val
  rwa [W.high]

lemma Approach.hit (u : Approach s m e o f rev B) (lo : a < t) (hi : t < c)
    (hw : 0 < w) : (nodes (U.wheel t).rim ∩ M.marks).Nonempty := by
  let j := (⟨0,hw⟩ : Fin w)
  exact ⟨_,U.stop_rim (by omega) (hi.le.trans s.size) (f j),
    M.marked j.isLt (by have := M.below; omega) (u.here lo hi j
      (U.leg_line (by omega) hi.le s.size (f j)).start)⟩

lemma Approach.land (u : Approach s m e o f rev B) (lo : a < t) (hi : t < c)
    {j : Fin w} (b : Buffered W i j) (y' : y ∈ U.leg t c (f j))
    (r : Via s.P (routeSet s M W Z i t) x y) : Landing s m W Z i t x e := by
  refine ⟨⟨_,_,_,_,u⟩,j,b,?_⟩
  rw [u.pin]
  apply r.trans
  apply Via.along (s.spoke lo hi (f j)) _ y' (U.leg_line (by omega) hi.le s.size _).finish
  intro v m
  refine ⟨?_,fun _ => .inr (b.whole M (u.here lo hi _ m))⟩
  exact .inr (U.leg_band (by omega) hi.le s.size (f j) m)

#print axioms routeSet
#print axioms Buffered
#print axioms Landing
#print axioms Receives
#print axioms Buffered.whole
#print axioms Buffered.locate
#print axioms Approach.hit
#print axioms Approach.land
end GNRS.Strip
