import Proofs.Combinatorics.GNRSStripShelf
import Proofs.Combinatorics.GNRSChannelAnnulusRow

/-!
# One bank of a channel transaction

The channel and its survey account for the radial paths and for
the planar side. An approach records just how the transaction
meets them. This common formulation treats the second bank on
the same wheel and the case of two separate wheels alike.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p₀ w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p₀ w h k} {m : Marks M R} {e rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q}

namespace Blocks
variable (W : Blocks w q) (i : Fin q)

def near : Fin w := ⟨W.base i,by have := W.space i; omega⟩

def far : Fin w := ⟨W.base i+W.count i+1,W.space i⟩

lemma near_lt : W.near i < W.far i := by simp only [near,far,Fin.mk_lt_mk]; omega

lemma order {i j : Fin q} (lt : i < j) : W.far i < W.near j := by
  have := W.gap lt
  change W.base i+W.count i+1 < W.base j
  rw [W.last,base]
  omega

lemma low : (W.near i).val+1 = W.left i-1 := W.first i

lemma high : (W.far i).val = W.right i+2 := W.last i

lemma limits {x : Fin w} (l : W.near i < x) (r : x < W.far i) :
    W.left i-1 ≤ x.val ∧ x.val ≤ W.right i+1 := by
  have := W.low i
  have := W.high i
  omega

lemma count_min : 3 ≤ W.count i := by unfold count; omega

lemma six (j : Fin 6) (many : 6 ≤ W.count i) :
    W.base i+1+j.val < W.base i+W.count i+1 := by omega

end Blocks

/-- Select all complete blocks strictly between the spare bars. -/
def Marks.face (m : Marks M R) (W : Blocks w q) (i : Fin q) (e : Bool) :=
  arc (m.block e) ((W.near i).val+1) (W.far i).val

def heldPart (U : Channel G n d) (a c : ℕ) (o : Fin n) (f : Fin w → Fin n)
    (W : Blocks w q) (i : Fin q) :=
  hold U a c o (f (W.near i)) (f (W.far i))

/-- All information about one bank used in the proof. The
condition on bar contacts is restricted to this angular span. -/
structure Approach (s : Survey U S K a c) (m : Marks M R)
    (e : Bool) (o : Fin n) (f : Fin w → Fin n) (rev : Bool) (B : List V) : Prop where
  sorted : Channel.Sorted o f rev
  pin : ∀ j : Fin w, m.pin e j.val = U.stop (c-1) (f j)
  order : Clear s.P Set.univ (arc (m.block e) 0 w ++ B)
  listed : nodes (arc (m.block e) 0 w) ⊆ nodes (U.wheel c).rim
  opposite : nodes (arc (m.block (!e)) 0 w) ∩ K ⊆ nodes B
  legs : ∀ j : Fin w, nodes (U.leg a c (f j)) ⊆ nodes (m.bar j.val)
  restrict : U.band (a+1) (c-(a+1)) ∩ R ⊆ nodes (U.wheel c).rim
  trace : ∀ t, a < t → t < c → ∀ l r (j : Fin w),
    sector (U.wheel t) o (f l) (f r) ∩ nodes (m.bar j.val) ⊆ nodes (U.run t (f j))

namespace Marks
variable (m : Marks M R) (W : Blocks w q) (i : Fin q) (e : Bool)

lemma face_sub : nodes (m.face W i e) ⊆ nodes (arc (m.block e) 0 w) := by
  intro x hx
  obtain ⟨j,_,hj,mj⟩ := arc_mem.mp hx
  exact arc_mem.mpr ⟨j,Nat.zero_le _,hj.trans (W.far i).isLt,mj⟩

lemma face_area (quiet : M.Quiet W Z i) : nodes (m.face W i e) ⊆ M.area W i Z := by
  intro x hx
  obtain ⟨j,l,r,mj⟩ := arc_mem.mp hx
  have lt := r.trans (W.far i).isLt
  have a := W.limits i (x := ⟨j,lt⟩) l r
  exact M.dom_cell W quiet a.1 a.2 (m.side e lt mj)

end Marks

namespace Approach
variable {B : List V} (p : Approach s m e o f rev B) (W : Blocks w q)
include p

lemma unique : Function.Injective f := by
  have h : Function.Injective (offset o ∘ f) :=
    (sorted_span p.sorted).elim StrictMono.injective StrictAnti.injective
  exact fun _ _ eq => h (congrArg (offset o) eq)

lemma disjoint {i j : Fin q} (ne : i ≠ j) :
    Disjoint (heldPart U a c o f W i) (heldPart U a c o f W j) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact hold_dis s.size (sorted_dis p.sorted (W.near_lt i) (W.order lt) (W.near_lt j))
  exact (hold_dis s.size (sorted_dis p.sorted (W.near_lt j) (W.order lt) (W.near_lt i))).symm

lemma here (lo : a < t) (hi : t < c) (j : Fin w) :
    nodes (U.leg t c (f j)) ⊆ M.cell j.val k :=
  fun _ z => m.sub j.isLt (p.legs j ((U.leg_parts s.pos lo.le hi.le s.size (f j)).2.sublist.subset z))

lemma off (lo : a < t) (hi : t < c) :
    Disjoint (nodes (U.wheel t).rim) R := by
  apply Set.disjoint_left.mpr
  intro x m h
  exact Set.disjoint_left.mp (U.apart t (hi.le.trans s.size) c s.size hi.ne) m
    (p.restrict ⟨.inl ⟨t,lo,by omega,m⟩,h⟩)

end Approach
#print axioms Blocks.near
#print axioms Blocks.far
#print axioms Blocks.near_lt
#print axioms Blocks.order
#print axioms Blocks.low
#print axioms Blocks.high
#print axioms Blocks.limits
#print axioms Blocks.count_min
#print axioms Blocks.six
#print axioms Marks.face
#print axioms heldPart
#print axioms Approach
#print axioms Marks.face_sub
#print axioms Marks.face_area
#print axioms Approach.unique
#print axioms Approach.disjoint
#print axioms Approach.here
#print axioms Approach.off
end GNRS.Strip
