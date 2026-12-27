import Proofs.Combinatorics.GNRSAssemblyAuxiliary

/-!
# Choosing and updating the temporary pair in every bag

Section 7 of `Papers/gnrs-article.tex`. The internal perturbations are
divided by the auxiliary list constant. Choose two slots with
compatible orders for both signs before reading the perturbation. The
same list bounds work after the update and each child receives its own
copy. A temporary pair only needs to be visible in the current bag.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem Relation Finset

variable {V : Type*} [Fintype V] {k m n : ℕ} {X : Set V} {h : V → ℝ}
  {f g : Fin m → V → ℝ} {a A M : ℝ}

omit [Fintype V] in
/-- On the station the two new entries need only agree with the common
mean. This gives the signed averaging condition used for trace gluing. -/
private lemma averaged_pair {i j : Fin m} (ne : i ≠ j)
    (off : ∀ t ∉ ({i,j} : Finset _), g t = f t)
    (ord : ∀ s ∈ ({i,j} : Finset _), ∀ t ∈ ({i,j} : Finset _),
      ∀ x ∈ X, ∀ y ∈ X, f s x < f s y → f t x ≤ f t y)
    (same : ∀ x ∈ X, g i x = g j x)
    (mean : ∀ x ∈ X, f i x + f j x = 2 * g i x) :
    Averaged X {i,j} f g := by
  refine ⟨off,ord,i,mem_insert_self ..,?_,?_⟩
  · intro t ht x hx
    rcases mem_insert.mp ht with eq | eq
    · rw [eq]
    · rw [mem_singleton.mp eq, same x hx]
  · intro x hx
    simpa only [sum_pair ne,card_pair ne,Nat.cast_ofNat] using mean x hx

section
variable [PseudoMetricSpace V]

omit [Fintype V] in
/-- A bound on the initial height leaves room for every table that can
be reached, including all intermediate tables at a single station. -/
lemma room_of_history (ha : 0 ≤ a) (hA : 0 ≤ A)
    (cutoff : ∀ x, |h x| + ((m : ℝ) - 1) * A ≤ M)
    (hist : ReflTransGen (Update a A) 0 f) : Room M h f := by
  have size (i x) : |h x| + |f i x| ≤ M := by
    have e := (list_bound ha hA hist).2.1 i x
    rw [Fintype.card_fin] at e
    exact (add_le_add_right e _).trans (cutoff x)
  exact ⟨fun i x => (abs_add_le _ _).trans (size i x),
    fun i x => (abs_sub _ _).trans (size i x)⟩

/-- Slot choice precedes the fresh noise. The new table preserves all
unselected entries and has a pair with difference twice the noise. -/
theorem reserve (small : X.ncard ≤ k) (free : Finset (Fin m))
    (many : (Nat.factorial k)^2 < free.card) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (cutoff : ∀ x, |h x| + ((m : ℝ) - 1) * A ≤ M)
    (hist : ReflTransGen (Update a A) 0 f) :
    ∃ i ∈ free, ∃ j ∈ free, i ≠ j ∧
      ∀ u : V → ℝ, (∀ x ∈ X, u x = 0) → (∀ x, |u x| ≤ A) →
      (∀ x y, |u x - u y| ≤ a * dist x y) →
      ∃ g, Update a A f g ∧ Move M h X f g ∧
        (∀ t ∉ ({i,j} : Finset _), g t = f t) ∧ ∀ x, g i x - g j x = 2 * u x := by
  let both (i : Fin m) (s : Bool) := if s then plus h f i else minus h f i
  obtain ⟨U,sub,card,ord⟩ := Law.select_slots (J := Bool) (n := 2) small free
    (by simpa using many) both
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
  refine ⟨i,sub (mem_insert_self ..),j,sub (by simp),ne,?_⟩
  intro u vanish mag lip
  let c (x : V) := (f i x + f j x) / 2
  let g (t : Fin m) := if t = i then c + u else if t = j then c - u else f t
  have left (x) : g i x = c x + u x := by simp [g]
  have right (x) : g j x = c x - u x := by simp [g,ne.symm]
  have off (t) (ht : t ∉ ({i,j} : Finset _)) : g t = f t := by
    simp only [mem_insert,mem_singleton,not_or] at ht
    simp [g,ht.1,ht.2]
  have step : Update a A f g := by
    refine ⟨{i,j},c,off,?_,?_,?_,?_⟩
    · intro x
      rw [sum_pair ne,card_pair ne,Nat.cast_ofNat]
      unfold c
      ring
    · intro x
      rw [sum_pair ne,card_pair ne,Nat.cast_ofNat,left,right]
      ring
    · intro t ht x
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · simpa only [left,add_sub_cancel_left] using mag x
      · rw [right,sub_right_comm,sub_self,zero_sub,abs_neg]
        exact mag x
    · intro t ht x y
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · simpa only [left,add_sub_cancel_left] using lip x y
      · rw [right,right,show (c x - u x - c x) - (c y - u y - c y) = -(u x-u y) by ring,
          abs_neg]
        exact lip x y
  refine ⟨g,step,⟨room_of_history ha hA cutoff hist,room_of_history ha hA cutoff (hist.tail step),
    {i,j},?_,?_⟩,off,fun x => by rw [left,right]; ring⟩
  · apply averaged_pair (f := plus h f) ne (fun t ht => by simp [plus,off t ht]) (fun s hs t ht => ord s hs t ht true)
    · intro x hx
      simp [plus,left,right,vanish x hx]
    · intro x hx
      simp [plus,left,vanish x hx,c]
      ring
  · apply averaged_pair (f := minus h f) ne (fun t ht => by simp [minus,off t ht]) (fun s hs t ht => ord s hs t ht false)
    · intro x hx
      simp [minus,left,right,vanish x hx]
    · intro x hx
      simp [minus,left,vanish x hx,c]
      ring

#print axioms room_of_history
#print axioms reserve

end

variable {G : SimpleGraph V} {l : V → V → ℝ}

/-- Install fresh noise at every bag, allowing a different pair of
slots at each update. All in-bag inequalities hold in the same law. -/
theorem temporary (T : Decomposition G n) (small : ∀ b, (T.input b).ncard ≤ k)
    (gc : G.Connected) (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hm : 0 < m) (many : (Nat.factorial k)^2 < m)
    (scale : ((m : ℝ) - 1) * a ≤ 1)
    (u : Fin (n+1) → V → ℝ) (zero : ∀ b, ∀ x ∈ T.input b, u b x = 0)
    (size : ∀ b x, |u b x| ≤ A)
    (lip : ∀ b x y, |u b x - u b y| ≤ a * distance G l x y) :
    ∃ L : Law V, Fits (distance G l) h L ∧
      ∀ b, ∀ x ∈ T.bag b, ∀ y ∈ T.bag b, 2 * |u b x - u b y| / m ≤ L.cost x y := by
  let _ := hl.metric gc
  -- The cutoff is common to all nodes so the constant cuts agree too.
  obtain ⟨r,hr⟩ := (Set.finite_range (fun x => |h x| + ((m:ℝ)-1)*A)).bddAbove
  let M := max 0 r
  have cutoff (x) : |h x| + ((m : ℝ) - 1) * A ≤ M :=
    le_max_of_le_right (hr ⟨x,rfl⟩)
  -- Carry only the history bound and the witness for the present bag.
  let D (b : Fin (n+1)) := {f : Fin m → V → ℝ // ReflTransGen (Update a A) 0 f ∧
    ∃ i j : Fin m, i ≠ j ∧ ∀ x, f i x - f j x = 2 * u b x}
  have next (b) (f : Fin m → V → ℝ) (hist : ReflTransGen (Update a A) 0 f) :
      ∃ q : D b, Move M h (T.input b) f q.val := by
    obtain ⟨i,_,j,_,ne,usePair⟩ := reserve (small b) (univ : Finset (Fin m))
      (by simpa using many) ha hA cutoff hist
    obtain ⟨g,step,ok,_,pair⟩ := usePair (u b) (zero b) (size b) (lip b)
    exact ⟨⟨g,hist.tail step,i,j,ne,pair⟩,ok⟩
  let link (b : Fin (n+1)) (q : D b) (p : D (T.parent b)) :=
    Move M h (T.input b) p.val q.val
  obtain ⟨root,_⟩ := next 0 0 .refl
  obtain ⟨F,compatible⟩ := T.chooseAlong link root (fun b _ p => next b p.val p.property.1)
  obtain ⟨L,fit,keep⟩ := auxiliary T gc hl hh ha hA hm (le_max_left 0 r) scale cutoff
    (fun b => (F b).val) (fun b => (F b).property.1)
    (fun b hb => ReflTransGen.single (compatible b hb))
  refine ⟨L,fit,fun b => ?_⟩
  obtain ⟨i,j,ne,pair⟩ := (F b).property.2
  exact keep b i j ne (u b) pair

#print axioms temporary

/-- One arbitrary ambient contraction per bag, vanishing at the input,
gives a global law at a cost depending only on the slot count. One may
take `m = (k!)² + 1` even when the tree branches or has large depth. -/
theorem temporary_contractions (T : Decomposition G n) (small : ∀ b, (T.input b).ncard ≤ k)
    (gc : G.Connected) (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (many : (Nat.factorial k)^2 < m)
    (v : Fin (n+1) → V → ℝ) (zero : ∀ b, ∀ x ∈ T.input b, v b x = 0)
    (lip : ∀ b x y, |v b x - v b y| ≤ distance G l x y) :
    ∃ L : Law V, Fits (distance G l) h L ∧
      ∀ b, ∀ x ∈ T.bag b, ∀ y ∈ T.bag b,
        2 * |v b x - v b y| / ((m : ℝ) * (m - 1)) ≤ L.cost x y := by
  have hm : 1 < m := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (Nat.factorial_pos k).ne')) many
  -- Divide by the bound for one coordinate in the list invariant.
  let B := (m : ℝ) - 1
  have hb : 0 < B := sub_pos.mpr (by exact_mod_cast hm)
  let u (b : Fin (n+1)) (x : V) := v b x / B
  obtain ⟨r,hr⟩ := (Set.finite_range (fun p : Fin (n+1) × V => |u p.1 p.2|)).bddAbove
  have size (b x) : |u b x| ≤ max 0 r := le_max_of_le_right (hr ⟨(b,x),rfl⟩)
  have inc (b x y) : |u b x - u b y| = |v b x - v b y| / B := by
    unfold u
    rw [← sub_div,abs_div,abs_of_pos hb]
  have scaled (b x y) : |u b x - u b y| ≤ (1 / B) * distance G l x y := by
    rw [inc,one_div,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (lip b x y) hb.le
  have scale : B * (1 / B) ≤ 1 := by rw [mul_one_div,div_self hb.ne']
  obtain ⟨L,fit,keep⟩ := temporary T small gc hl hh (by positivity : 0 ≤ 1 / B)
    (le_max_left 0 r) (Nat.zero_lt_of_lt hm) many scale u
    (fun b x hx => by simp [u,zero b x hx]) size scaled
  refine ⟨L,fit,?_⟩
  intro b x hx y hy
  have e := keep b x hx y hy
  rw [inc,← mul_div_assoc,div_div,mul_comm B] at e
  exact e

#print axioms temporary_contractions
end GNRS.Assembly.Slots
