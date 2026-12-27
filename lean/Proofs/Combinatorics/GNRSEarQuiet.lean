import Proofs.Combinatorics.GNRSEarTransfer

/-!
# An interval protected by a planar region

A connected set inside the region joins two points of the initial
interval. Every disjoint connected set touching the open interval
between them stays in the region and has no rim contact outside that
open interval. Thus a crooked transaction has no path inside it
between two points of the initial interval. A minimal such path would
be peripheral.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G : SimpleGraph V} {S Z A : Set V} {n k t : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {U : Bend.Chord n → Set V} {p : Bend.Chord n}
  {T : I → Set V} {a b : Fin n}

/-- Protection of the first t rim positions by the region Z. -/
def Quiet (G : SimpleGraph V) (S : Set V) (f : Fin n → V) (t : ℕ) (Z : Set V) : Prop :=
  ∀ A ⊆ S, (G.induce A).Connected → A ⊆ Z →
    ∀ i j : Fin n, j.val < t → f i ∈ A → f j ∈ A →
      ∀ B ⊆ S, (G.induce B).Connected → Disjoint A B →
        ∀ x, i < x → x < j → f x ∈ B →
          B ⊆ Z ∧ ∀ y, f y ∈ B → i < y ∧ y < j

/-- One route in the region with both ends in the protected interval. -/
def Enclosed (U : Bend.Chord n → Set V) (M : Bend.Family n)
    (t : ℕ) (Z : Set V) (d : ℕ) : Prop :=
  ∃ p ∈ M, U p ⊆ Z ∧ ∃ i ∈ p, ∃ j ∈ p, i < j ∧ j.val < t ∧ j.val - i.val = d

lemma enclosed (hp : p ∈ M) (sub : U p ⊆ Z) (h : Bend.Matching M)
    (ends : ∀ i ∈ p, a < i ∧ i < b) (bound : b.val < t) :
    ∃ d < b.val - a.val, Enclosed U M t Z d := by
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (h.two p hp)
  have hi : i ∈ p := by simp [eq]
  have hj : j ∈ p := by simp [eq]
  have u := ends _ hi
  have v := ends _ hj
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact ⟨j.val - i.val,by omega,p,hp,sub,i,hi,j,hj,ij,by omega,rfl⟩
  exact ⟨i.val - j.val,by omega,p,hp,sub,j,hj,i,hi,ji,by omega,rfl⟩

lemma Quiet.no_path (q : Quiet G S f t Z) (r : Routes G S f M U) (c : Bend.Crooked M)
    (d : ℕ) : ¬ Enclosed U M t Z d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro ⟨p,hp,sub,i,hi,j,hj,ij,bound,rfl⟩
    obtain ⟨x,⟨p',hp',hx⟩,o⟩ := c.nonperipheral p hp i hi j hj ij.ne
    unfold Bend.Between at o
    have ne : p ≠ p' := by
      rintro rfl
      rw [c.pair hp hi hj ij.ne,Finset.mem_insert,Finset.mem_singleton] at hx
      omega
    have path := r.route p hp
    have other := r.route p' hp'
    obtain ⟨region,ends⟩ := q _ path.sub path.conn sub i j bound
      ((path.ends i).mpr hi) ((path.ends j).mpr hj)
      _ other.sub other.conn (r.disjoint p hp p' hp' ne)
      x (by omega) (by omega) ((other.ends x).mpr hx)
    obtain ⟨s,lt,h⟩ := enclosed hp' region c.toMatching (a := i)
      (fun y hy => ends y ((other.ends y).mpr hy)) bound
    exact ih s lt h

lemma Quiet.no_marks (q : Quiet G S f t Z) (r : Routes G S f M U) (c : Bend.Crooked M)
    (sub : A ⊆ S) (conn : (G.induce A).Connected) (region : A ⊆ Z)
    (bound : b.val < t) (left : f a ∈ A) (right : f b ∈ A)
    (unused : Disjoint A (used M U)) (x : Fin n) (hx : a < x) (xh : x < b) :
    ¬ Bend.Marked M x := by
  rintro ⟨p,hp,m⟩
  have path := r.route p hp
  have off : Disjoint A (U p) :=
    unused.mono_right (show U p ⊆ used M U from fun _ h => ⟨p,hp,h⟩)
  obtain ⟨contained,ends⟩ := q A sub conn region a b bound left right
    _ path.sub path.conn off x hx xh ((path.ends _).mpr m)
  obtain ⟨s,_,h⟩ := enclosed hp contained c.toMatching (a := a)
    (fun y hy => ends y ((path.ends y).mpr hy)) bound
  exact q.no_path r c s h

/-- Each buffer spans all the designated rim points A. The rerouting
lemma gives a transaction missing one buffer, hence missing A. -/
theorem Quiet.avoid [Finite V] [Fintype I] (q : Quiet G S f t Z)
    (h : Crooked G S f k) (hk : 4 ≤ k) (inj : Function.Injective f)
    (size : 2 * k + 2 ≤ Fintype.card I) (b : Buffers G T)
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (sub : ∀ i, T i ⊆ S)
    (region : ∀ i, T i ⊆ Z)
    (span : ∀ i, ∃ a b : Fin n, b.val < t ∧ f a ∈ T i ∧ f b ∈ T i ∧
      ∀ x, f x ∈ A → a < x ∧ x < b) (rim : A ⊆ Set.range f) :
    ∃ M U, Bend.Crooked M ∧ M.card = k ∧ Routes G S f M U ∧ Disjoint A (used M U) := by
  have start (i) : (T i ∩ Set.range f).Nonempty := by
    obtain ⟨a,_,_,m,_⟩ := span i
    exact ⟨_,m,a,rfl⟩
  obtain ⟨M,U,c,sz,r,i,unused⟩ := h.avoid hk inj size b apart sub start
  obtain ⟨a,d,bound,left,right,inside⟩ := span i
  refine ⟨M,U,c,sz,r,Set.disjoint_left.mpr ?_⟩
  intro x hx h
  obtain ⟨x,rfl⟩ := rim hx
  obtain ⟨l,u⟩ := inside x hx
  exact q.no_marks r c (sub i) (b i) (region i) bound left right unused x l u (r.mark.mpr h)

#print axioms Quiet
#print axioms Enclosed
#print axioms enclosed
#print axioms Quiet.no_path
#print axioms Quiet.no_marks
#print axioms Quiet.avoid
end GNRS.Ear
