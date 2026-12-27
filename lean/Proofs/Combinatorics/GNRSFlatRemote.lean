module

public import Proofs.Combinatorics.GNRSFlatStrips
public import Proofs.Combinatorics.GNRSFlatSort
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Joining remote ends

Successive selections sort the endpoints by row and then column.
The exceptional case, in which both coordinates are constant, is why
the mesh cells have been trimmed to unions of four simple paths.
-/

@[expose] public section

namespace GNRS.Flat.Mesh.Jumps
open SimpleGraph Disc

variable {V α : Type*} {G : SimpleGraph V} {w h p a b q k : ℕ} {M : Mesh G w h}
  (J : Jumps M p a b α) {S : Finset α} {U : Set V}

/-- Select on a single path of the cell cover, and then sort its
indices against the prescribed core order. -/
theorem one_cell {x y : ℕ} (xw : x < w) (yh : y < h) (into : M.cell x y ⊆ U)
    (f : Fin k → α) (mem : ∀ i, f i ∈ S) (inc : StrictMono (J.x ∘ f))
    (hit : ∀ i, J.tail (f i) ∈ M.cell x y) (pos : 0 < q)
    (large : 4*((2*q-1)*(2*q-1)+1) ≤ k) : Nonempty (Links J S U q) := by
  obtain ⟨L,prop,cover⟩ := M.cover xw yh
  choose color hc using fun i => cover _ (hit i)
  obtain ⟨c,card⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color
    (n := (2*q-1)*(2*q-1)+1) (by simpa only [Fintype.card_fin] using large)
  let T := Finset.univ.filter (fun i => color i = c)
  have big : (2*q-1)*(2*q-1) < Fintype.card T := by
    rw [Fintype.card_coe]
    exact card
  let g (i : T) := f i.val
  have ix : Function.Injective (J.x ∘ g) := inc.injective.comp Subtype.val_injective
  have all (i : T) : J.tail (g i) ∈ L c := by
    rw [← (Finset.mem_filter.mp i.property).2]
    exact hc i.val
  choose z small loc using fun i => List.mem_iff_getElem.mp (all i)
  have iz : Function.Injective z := by
    intro i j eq
    have same : J.tail (g i) = J.tail (g j) := by rw [← loc i,← loc j]; simp only [eq]
    exact ix (congrArg J.x (J.tail_inj same))
  have good (e : Fin (2*q) → T) (up : StrictMono ((J.x ∘ g) ∘ e))
      (sorted : StrictMono (z ∘ e) ∨ StrictAnti (z ∘ e)) :
      Nonempty (Links J S U q) :=
    pair_line pos (g ∘ e) (fun i => mem (e i).val) up (z ∘ e) sorted (L c)
      (prop c).1 (prop c).2.1 ((prop c).2.2.trans into) (fun i => small (e i))
      (fun i => loc (e i))
  rcases Bend.finite_es (s := 2*q) (t := 2*q) _ _ ix iz (by omega) (by omega) big with
    ⟨e,up,mono⟩ | ⟨e,up,anti⟩
  · exact good e up (.inl mono)
  exact good e up (.inr anti)

private theorem cost_ge (m : ℕ) : m ≤ sortCost m := by
  unfold sortCost
  by_cases pos : 0 < m-1
  · have := Nat.le_mul_of_pos_right (m-1) pos
    have := Nat.le_mul_of_pos_right ((m-1)*(m-1)) pos
    omega
  omega

/-- In a reserve rectangle, one nonconstant coordinate is enough to
join successive pairs by disjoint horizontal or vertical strips. -/
theorem reserve {l r t d : ℕ} (rw : r < w) (dh : d < h)
    (ends : ∀ i ∈ S, l ≤ J.u i ∧ J.u i ≤ r ∧ t ≤ J.v i ∧ J.v i ≤ d)
    (pos : 0 < q) (large : remoteCost q ≤ S.card) :
    Nonempty (Links J S (M.rect l r t d) q) := by
  let n := 4*((2*q-1)*(2*q-1)+1)
  have room : 2*q ≤ n := by
    unfold n
    have := Nat.le_mul_of_pos_right (2*q-1) (show 0 < 2*q-1 by omega)
    omega
  have len := room.trans (cost_ge n)
  have size : sortCost (sortCost n) ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    exact large
  obtain ⟨e,ex,ev⟩ := sort3 (fun i : S => J.x i.val) (fun i => J.v i.val)
    (J.x_inj.comp Subtype.val_injective) (fun i => (J.valid i.val).1)
    (show 1 ≤ sortCost n by omega) size
  let f i := (e i).val
  have inc : StrictMono (J.x ∘ f) := ex
  have mem (i) : f i ∈ S := (e i).property
  obtain ⟨lx,xr,ty,yd⟩ := ends _ (mem ⟨0,by omega⟩)
  have lr := lx.trans xr
  have td := ty.trans yd
  have rows (order : StrictMono (J.v ∘ f) ∨ StrictAnti (J.v ∘ f)) :
      Nonempty (Links J S (M.rect l r t d) q) := by
    let g := Fin.castLE len
    have sort : StrictMono ((J.v ∘ f) ∘ g) ∨ StrictAnti ((J.v ∘ f) ∘ g) :=
      order.imp (fun u => u.comp (Fin.strictMono_castLE len))
        (fun v => v.comp_strictMono (Fin.strictMono_castLE len))
    apply pair_strips (s := t) (t := d) (f ∘ g) (fun i => mem _)
      (inc.comp (Fin.strictMono_castLE len)) _ sort
      (fun _ => (ends _ (mem _)).2.2) (M.rect l r)
    · exact fun _ _ h k => M.rect_mono le_rfl le_rfl h k
    · exact fun _ _ _ h k => M.rect_conn lr rw h (lt_of_le_of_lt k dh)
    · intro i lo hi a b
      obtain ⟨x,y,_⟩ := ends _ (mem (g i))
      exact M.sub_rect x y a b (J.finish _)
    exact fun _ _ _ _ h k sep => M.rect_dis rw (lt_of_le_of_lt h dh) rw
      (lt_of_le_of_lt k dh) (.inr (.inr sep))
  rcases ev with mono | anti | same
  · exact rows (.inl mono)
  · exact rows (.inr anti)
  obtain ⟨g,hx,hu⟩ := sort3 (J.x ∘ f) (J.u ∘ f) inc.injective
    (fun i => (J.valid (f i)).1) (show 1 ≤ n by omega)
    (by rw [Fintype.card_fin])
  have columns (order : StrictMono ((J.u ∘ f) ∘ g) ∨ StrictAnti ((J.u ∘ f) ∘ g)) :
      Nonempty (Links J S (M.rect l r t d) q) := by
    let m := Fin.castLE room
    have sort : StrictMono (((J.u ∘ f) ∘ g) ∘ m) ∨ StrictAnti (((J.u ∘ f) ∘ g) ∘ m) :=
      order.imp (fun u => u.comp (Fin.strictMono_castLE room))
        (fun v => v.comp_strictMono (Fin.strictMono_castLE room))
    apply pair_strips (s := l) (t := r) ((f ∘ g) ∘ m) (fun i => mem _)
      (hx.comp (Fin.strictMono_castLE room)) _ sort
      (fun i => ⟨(ends _ (mem _)).1,(ends _ (mem _)).2.1⟩)
      (fun u v => M.rect u v t d)
    · exact fun _ _ h k => M.rect_mono h k le_rfl le_rfl
    · exact fun _ _ _ h k => M.rect_conn h (lt_of_le_of_lt k rw) td dh
    · intro i lo hi a b
      obtain ⟨_,_,x,y⟩ := ends _ (mem (g (m i)))
      exact M.sub_rect a b x y (J.finish _)
    exact fun _ _ _ _ h k sep => M.rect_dis (lt_of_le_of_lt h rw) dh
      (lt_of_le_of_lt k rw) dh (by omega)
  rcases hu with mono | anti | fixed
  · exact columns (.inl mono)
  · exact columns (.inr anti)
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨u,v,x,y⟩ := ends _ (mem (g j))
  apply J.one_cell (lt_of_le_of_lt v rw) (lt_of_le_of_lt y dh)
    (M.sub_rect u v x y) (f ∘ g) (fun i => mem _) hx _ pos le_rfl
  intro i
  have e₁ : J.u (f (g i)) = J.u (f (g j)) := fixed i j
  have e₂ : J.v (f (g i)) = J.v (f (g j)) := same _ _
  rw [← e₁,← e₂]
  exact J.finish _

end GNRS.Flat.Mesh.Jumps
