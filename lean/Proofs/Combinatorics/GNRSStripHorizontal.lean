import Proofs.Combinatorics.GNRSStripFunnel

/-!
# Retaining each horizontal layer in the local graph

All bar contacts of the middle arc come from strictly intermediate
columns. These are in the marked area. Conversely the arc meets
every intermediate column. So the whole arc is retained whenever
its private reserve is undamaged.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z I L Y : Set V}
    {p₀ w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p₀ w h k} {m : Marks M R} {e rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {B : List V} {W : Blocks w q}

namespace Approach
variable (p : Approach s m e o f rev B)
include p


variable (lo : a < t) (hi : t < c) (r : Shelf U t o (f (W.near i)) (f (W.far i)) L Y)
include lo hi r

/-- A selected leg in an interior column meets the middle arc at
its designated incoming endpoint. -/
lemma meets {j : Fin w} (l : W.near i < j) (h : j < W.far i) :
    U.stop (t-1) (f j) ∈ L :=
  r.has _ (sorted_inside p.sorted l h) (U.stop_block (a := t) (by omega)
    (hi.le.trans s.size) (f j))

lemma retained {j : Fin w} (l : W.near i < j) (h : j < W.far i) :
    (L ∩ (M.layers W).zone 1 i).Nonempty := by
  have lim := W.limits _ l h
  have head := (U.leg_line (a := t) (by omega) hi.le s.size (f j)).start
  exact ⟨_,p.meets lo hi r l h,M.cells W lim.1 lim.2 (p.here lo hi j head)⟩

lemma belongs {x : V} {j : Fin w} (m' : x ∈ L) (b : x ∈ m.bar j.val) :
    W.near i < j ∧ j < W.far i := by
  have h := p.trace t lo hi _ _ j ⟨r.small m',b⟩
  obtain ⟨z,spread',v⟩ := r.small m'
  have hz : z = f j := by
    by_contra ne
    exact Set.disjoint_left.mp ((U.wheel t).apart _ _ ne) v
      (U.run_sub (by omega) (hi.trans_le s.size) (f j) h)
  subst z
  have ne : j ≠ W.near i := by
    rintro rfl
    exact Set.disjoint_left.mp r.clear m' (.inl h)
  have ne' : j ≠ W.far i := by
    rintro rfl
    exact Set.disjoint_left.mp r.clear m' (.inr h)
  have lt := W.near_lt i
  refine ⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · exact fun l => sorted_outside p.sorted (l.lt_of_ne ne) lt spread'
  intro h
  have z := h.lt_of_ne ne'.symm
  simp only [spread,mem_ofPred_eq] at spread'
  rcases sorted_span p.sorted with a|a <;> have one := a lt <;> have two := a z <;>
    simp only [Function.comp_apply] at one two <;> omega

lemma body : L ⊆ S \ R := by
  intro x h
  exact ⟨s.available (.inl ⟨t,lo.le,by omega,r.on_rim h⟩),
    Set.disjoint_left.mp (p.off lo hi) (r.on_rim h)⟩

lemma central : L ∩ M.marks ⊆ (M.layers W).zone 1 i := by
  rintro x ⟨m',j,hj,y,hy,h⟩
  obtain ⟨sx,out⟩ := p.body lo hi r m'
  have eq : y = k :=
    by_contra fun ne => Set.disjoint_left.mp (M.outside hj hy ne) sx h
  subst y
  have b : x ∈ m.bar j := by
    rw [m.cover hj] at h
    exact h.resolve_left fun e =>
      out ((m.meet hj) ▸ e : x ∈ M.cell j k ∩ R).2
  obtain ⟨l,u⟩ := p.belongs lo hi r (j := ⟨j,hj⟩) m' b
  have z := W.limits i l u
  exact M.cells W z.1 z.2 h

omit p lo hi r in
lemma slot : ∃ j, W.near i < j ∧ j < W.far i := by
  have enough := W.count_min i
  have small := W.space i
  refine ⟨⟨W.base i+1,by omega⟩,?_,?_⟩ <;>
    simp only [Blocks.near,Blocks.far,Fin.mk_lt_mk] <;> omega

theorem horizontal (clean : Disjoint (heldPart U a c o f W i) Z) :
    L ⊆ M.area W i Z \ R ∧ (Steiner.internal G (M.area W i Z) |>.induce L).Connected := by
  have live : L ⊆ S \ Z := fun _ m => ⟨(p.body lo hi r m).1,
    Set.disjoint_left.mp clean (held lo hi (r.small m))⟩
  obtain ⟨j,h,b⟩ := slot (W := W) (i := i)
  have hit := p.retained lo hi r h b
  have conn := r.middle (hit.mono inter_subset_left)
  have sub : L ⊆ M.area W i Z := domain_of_connected live (p.central lo hi r) conn hit
  exact ⟨fun _ m => ⟨sub m,(p.body lo hi r m).2⟩,
    conn.mono fun x y e => ⟨e,sub x.property,sub y.property⟩⟩

#print axioms meets
#print axioms retained
#print axioms belongs
#print axioms body
#print axioms central
#print axioms slot
#print axioms horizontal
end Approach
end GNRS.Strip
