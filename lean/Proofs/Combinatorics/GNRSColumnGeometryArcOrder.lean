import Proofs.Combinatorics.GNRSColumnGeometryRotation

/-!
# Finding two complementary arcs of a cyclic order

Mark two families of neighbors of a vertex. No four distinct marks
alternate, and at most two marks belong to both families. A suitable
cut and a possible reflection put the first family before the second,
with a shared mark allowed at either end. The mark at the cut is
emitted as p so that its two copies can later be separated.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x p a b c d : V}
  {A B : Set V}

namespace Rotation

/-- Reverse every order, keeping the cuts. -/
def revRank (r : V → ℕ) (i : V) := Finset.univ.sup r - r i

lemma rev_lt (r : V → ℕ) {i j : V} (lt : r i < r j) : revRank r j < revRank r i := by
  have h : r j ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ _)
  unfold revRank
  omega

lemma rev_sign (r : V → ℕ) (i j : V) : sign (revRank r i) (revRank r j) = -sign (r i) (r j) := by
  rcases lt_trichotomy (r i) (r j) with h | h | h
  · rw [sign_gt (rev_lt _ h),sign_lt h]
  · simp [revRank,h]
  · rw [sign_lt (rev_lt _ h),sign_gt h,neg_neg]

/-- Reflection negates the entire intersection sum. -/
def reflect (D : Rotation G) : Rotation G where
  rank v := revRank (D.rank v)
  inj v := by
    intro i hi j hj e
    apply D.inj v hi hj
    exact le_antisymm (le_of_not_gt fun h => (rev_lt _ h).ne e)
      (le_of_not_gt fun h => (rev_lt _ h).ne e.symm)
  flat c d hc hd := by
    have h := D.flat c d hc hd
    unfold pair at h ⊢
    simp only [rev_sign,mul_neg,Finset.sum_neg_distrib,h,neg_zero]

/-- Move the cut at x so that p comes first. -/
def start (D : Rotation G) (x p : V) := D.shift (fun _ => D.rank x p)

lemma start_lt (D : Rotation G) (hp : G.Adj x p) (ha : G.Adj x a) (ne : a ≠ p) :
    (D.start x p).rank x p < (D.start x p).rank x a := by
  exact lt_of_le_of_ne (shift_first _ _ _) fun e => ne ((D.start x p).inj x hp ha e).symm

/-- If both entries are after the pivot, reversing and cutting there
again reverses their comparison. -/
lemma restart (D : Rotation G) (pa : D.rank x p < D.rank x a)
    (ab : D.rank x a < D.rank x b) :
    (D.reflect.start x p).rank x b < (D.reflect.start x p).rank x a := by
  have ap := rev_lt _ pa
  have ba := rev_lt _ ab
  change Spin.shift (revRank (D.rank x)) (revRank (D.rank x) p) b <
    Spin.shift (revRank (D.rank x)) (revRank (D.rank x) p) a
  rw [Spin.shift,Spin.shift,ite_eq_left (ba.trans ap),ite_eq_left ap]
  omega

end Rotation

/-- The combinatorial constraints imposed by the two obstructions. -/
structure Marks (G : SimpleGraph V) (x : V) (A B : Set V) : Prop where
  left : ∀ i ∈ A, G.Adj x i
  right : ∀ i ∈ B, G.Adj x i
  few : ∀ i ∈ A ∩ B, ∀ j ∈ A ∩ B, ∀ k ∈ A ∩ B, i ≠ j → i ≠ k → j ≠ k → False
  avoid : ∀ (D : Rotation G) (a b c d : V), a ∈ A → b ∈ B → c ∈ A → d ∈ B →
    D.rank x a < D.rank x b → D.rank x b < D.rank x c → D.rank x c < D.rank x d → False
  avoid' : ∀ (D : Rotation G) (a b c d : V), a ∈ B → b ∈ A → c ∈ B → d ∈ A →
    D.rank x a < D.rank x b → D.rank x b < D.rank x c → D.rank x c < D.rank x d → False

namespace Marks

/-- Cut-order comparison. A possible second shared mark appears at
the end of the first block and the start of the second. -/
def Ordered (D : Rotation G) (x : V) (A B : Set V) (p : V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ≠ p → b ≠ p → D.rank x a ≤ D.rank x b

variable (M : Marks G x A B)
include M

/-- A mixed pivot reduces the problem to two possible orientations.
Both types of reversal at once would force an alternating quadruple
or three mixed points. -/
lemma orient (D : Rotation G) (hp : p ∈ A ∩ B)
    (first : ∀ i, G.Adj x i → i ≠ p → D.rank x p < D.rank x i) :
    Ordered D x A B p ∨ Ordered D x B A p := by
  by_contra! h
  unfold Ordered at h
  push Not at h
  obtain ⟨⟨a,ha,b,hb,na,nb,ba⟩,⟨d,hd,c,hc,nd,nc,cd⟩⟩ := h
  have pb := first b (M.right b hb) nb
  have pc := first c (M.left c hc) nc
  rcases lt_trichotomy (D.rank x b) (D.rank x c) with bc | bc | cb
  · exact M.avoid D p b c d hp.1 hb hc hd pb bc cd
  · have eq := D.inj x (M.right b hb) (M.left c hc) bc
    subst c
    rcases lt_trichotomy (D.rank x a) (D.rank x d) with ad | ad | da
    · exact M.avoid D p b a d hp.1 hb ha hd pb ba ad
    · have eqa := D.inj x (M.left a ha) (M.right d hd) ad
      subst d
      exact M.few p hp b ⟨hc,hb⟩ a ⟨ha,hd⟩ nb.symm na.symm (ne_of_apply_ne _ ba.ne)
    · exact M.avoid' D p b d a hp.2 hc hd ha pb cd da
  · exact M.avoid' D p c b a hp.2 hc hb ha pc cb ba

/-- With no mixed mark, start at any point of A. The B points
occupy an interval free of A points. Cut immediately after its end. -/
lemma separate (D : Rotation G) (dis : Disjoint A B) :
    ∃ E : Rotation G, ∀ a ∈ A, ∀ b ∈ B, E.rank x a < E.rank x b := by
  by_cases left : A.Nonempty
  · obtain ⟨p,hp⟩ := left
    by_cases right : B.Nonempty
    · let F := D.start x p
      obtain ⟨b,hb,least⟩ := Set.exists_min_image B (F.rank x) (Set.toFinite _) right
      obtain ⟨d,hd,greatest⟩ := Set.exists_max_image B (F.rank x) (Set.toFinite _) right
      have pb : F.rank x p < F.rank x b := D.start_lt (M.left _ hp) (M.right _ hb)
        (fun e => Set.disjoint_left.mp dis hp (e ▸ hb))
      refine ⟨F.shift (fun _ => F.rank x d + 1),?_⟩
      intro a ha j hj
      have nj (k : V) (hk : k ∈ B) : F.rank x a ≠ F.rank x k :=
        fun eq => Set.disjoint_left.mp dis ha ((F.inj x (M.left _ ha) (M.right _ hk) eq).symm ▸ hk)
      have alt : F.rank x a < F.rank x b ∨ F.rank x d < F.rank x a := by
        by_contra! h
        exact M.avoid F p b a d hp hb ha hd pb (lt_of_le_of_ne h.1 (nj b hb).symm)
          (lt_of_le_of_ne h.2 (nj d hd))
      have bj := least j hj
      have jd := greatest j hj
      have bound : F.rank x a ≤ Finset.univ.sup (F.rank x) :=
        Finset.le_sup (f := F.rank x) (Finset.mem_univ _)
      change shift (F.rank x) (F.rank x d + 1) a < shift (F.rank x) (F.rank x d + 1) j
      unfold shift
      split_ifs <;> omega
    · exact ⟨D,fun _ _ b hb => (right ⟨b,hb⟩).elim⟩
  · exact ⟨D,fun a ha => (left ⟨a,ha⟩).elim⟩

/-- The final orientation, with a possible common mark first. -/
lemma arrange (D : Rotation G) : ∃ (E : Rotation G) (p : V),
    Ordered E x A B p ∧ (p ∈ A ∩ B ∨ p = x) ∧
      (∀ i, G.Adj x i → i ≠ p → E.rank x p < E.rank x i ∨ p = x) := by
  by_cases mixed : (A ∩ B).Nonempty
  · obtain ⟨p,hp⟩ := mixed
    have ap := M.left _ hp.1
    let F := D.start x p
    have first (i : V) (e : G.Adj x i) (ne : i ≠ p) : F.rank x p < F.rank x i :=
      D.start_lt ap e ne
    rcases M.orient F hp first with h|h
    · exact ⟨F,p,h,.inl hp,fun i e ne => .inl (first i e ne)⟩
    refine ⟨F.reflect.start x p,p,?_,.inl hp,fun i e ne => .inl (F.reflect.start_lt ap e ne)⟩
    intro a ha b hb na nb
    rcases (h b hb a ha nb na).eq_or_lt with eq | lt
    · rw [F.inj x (M.right _ hb) (M.left _ ha) eq]
    · exact (F.restart (first b (M.right _ hb) nb) lt).le
  obtain ⟨E,h⟩ := M.separate D (Set.disjoint_left.mpr fun v ha hb => mixed ⟨v,ha,hb⟩)
  exact ⟨E,x,fun a ha b hb _ _ => (h a ha b hb).le,.inr rfl,fun _ _ _ => .inr rfl⟩

end Marks

#print axioms Rotation.rev_lt
#print axioms Rotation.rev_sign
#print axioms Rotation.reflect
#print axioms Rotation.start_lt
#print axioms Rotation.restart
#print axioms Marks.orient
#print axioms Marks.separate
#print axioms Marks.arrange

end GNRS.Column
