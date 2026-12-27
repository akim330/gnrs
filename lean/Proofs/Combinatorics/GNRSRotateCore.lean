import Proofs.Combinatorics.GNRSRotateMoves
import Proofs.Combinatorics.GNRSRotateLayer

/-!
# Changing the ordered endpoints inside a channel

This is a qualitative form of Kawarabayashi, Thomas and Wollan,
arXiv:2010.12397, Lemma 4.6. Take m gates of row a and m gates of row b
in the same cyclic order, read from two independent cuts. If the channel
has at least 2m columns and at least 8m rows between the two, disjoint
connected sets join corresponding gates inside the band between
the rows. The number of rows does not depend on the number of columns.
On row b these sets contain nothing but their own gates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Rotate
open SimpleGraph Disc Set Round Depth Flat Bend

variable {V : Type*} {G : SimpleGraph V} {m n d a b : ℕ}

/-- Disjoint connected sets joining gate i of row a to gate τ i of row b,
for all sites i in X. -/
structure Shift (U : Channel G n d) (a b : ℕ) (X : Set (Fin n)) (τ : Fin n → Fin n)
    (A : Fin n → Set V) : Prop where
  conn : ∀ i ∈ X, (G.induce (A i)).Connected
  sub : ∀ i ∈ X, A i ⊆ U.band a (b-a)
  start : ∀ i ∈ X, U.stop (a-1) i ∈ A i
  stop : ∀ i ∈ X, U.stop (b-1) (τ i) ∈ A i
  rim : ∀ i ∈ X, ∀ z ∈ A i, z ∈ nodes (U.wheel b).rim → z = U.stop (b-1) (τ i)
  disjoint : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (A i) (A j)

/-- The version with a common labelling of the sites and the targets. -/
theorem rotate (U : Channel G n d) {x y : Fin m → Fin n} {u v : Fin n}
    (hx : StrictMono (clock u ∘ x)) (hy : StrictMono (clock v ∘ y)) (wide : 2*m ≤ n)
    (ha : 1 ≤ a) (long : a+rotateDepth m ≤ b) (bd : b ≤ d) :
    ∃ A : Fin m → Set V,
      (∀ i, (G.induce (A i)).Connected) ∧ (∀ i, A i ⊆ U.band a (b-a)) ∧
      (∀ i, U.stop (a-1) (x i) ∈ A i) ∧ (∀ i, U.stop (b-1) (y i) ∈ A i) ∧
      (∀ i j, U.stop (a-1) (x j) ∈ A i → j = i) ∧
      (∀ i j, U.stop (b-1) j ∈ A i → j = y i) ∧
      (∀ i, ∀ z ∈ A i, z ∈ nodes (U.wheel b).rim → z = U.stop (b-1) (y i)) ∧
      ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  rcases Nat.eq_zero_or_pos m with rfl|pos
  · exact ⟨fun _ => ∅,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  let P := unroll 0 u x
  let Q := unroll 2 v y
  have p : Unrolled m n P := unrolled pos 0 u x hx
  have q : Unrolled m n Q := unrolled pos 2 v y hy
  -- Column positions of site i after t rounds.
  let C (i : Fin m) (t : ℕ) := place P Q t i.val
  have mono (i) : ∀ t, C i t ≤ C i (t+1) := fun t => place_step p t i.val
  have k : 0 < b-a := by unfold rotateDepth at long; omega
  have room : a+(b-a) ≤ d := by omega
  have eb : a+(b-a) = b := by omega
  have first (i) : wrap u (C i 0) = x i := by
    change wrap u (place P Q 0 i.val) = x i
    rw [place_zero (fun j => (unroll_near u v x y j).1)]
    rw [unroll_at]
    exact wrap_clock u u (x i) 0
  have final (i) : wrap u (C i (b-a)) = y i := by
    change wrap u (place P Q (b-a) i.val) = y i
    rw [place_end p wide (unroll_near u v x y i.val).2 (by omega)]
    rw [unroll_at]
    exact wrap_clock u v (y i) 2
  let A (i : Fin m) := reserve U u (C i) a (b-a)
  have start (i) : U.stop (a-1) (x i) ∈ A i := by
    rw [← first i]
    exact reserve_start U u (mono i) ha k room
  have stop (i) : U.stop (b-1) (y i) ∈ A i := by
    rw [← final i]
    have h : U.stop (a+(b-a)-1) (wrap u (C i (b-a))) ∈ A i := .inl rfl
    rwa [eb] at h
  have rim (i) : ∀ z ∈ A i, z ∈ nodes (U.wheel b).rim → z = U.stop (b-1) (y i) := by
    intro z m w
    have h := reserve_rim U u room m (by rwa [eb])
    rwa [final i,eb] at h
  have dis : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    have half (i j : Fin m) (ij : i < j) : Disjoint (A i) (A j) :=
      reserve_dis U u (mono i) (mono j) k room (fun t => place_apart p q t ij j.isLt)
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact half i j lt
    exact (half j i gt).symm
  refine ⟨A,fun i => reserve_conn U u (mono i) k room,fun i => reserve_band U u ha room,
    start,stop,?_,?_,rim,dis⟩
  · intro i j h
    by_contra ne
    exact Set.disjoint_left.mp (dis i j (Ne.symm ne)) h (start j)
  intro i j h
  exact U.inj (by omega) bd (rim i _ h (U.stop_rim (by omega) bd j))

/-- The map τ keeps the cyclic order on X. The two cuts are arbitrary. -/
def Turns (X : Set (Fin n)) (τ : Fin n → Fin n) : Prop :=
  ∃ u v, ∀ i ∈ X, ∀ j ∈ X, clock u i < clock u j → clock v (τ i) < clock v (τ j)

theorem Turns.inj {X : Set (Fin n)} {τ : Fin n → Fin n} (h : Turns X τ) : X.InjOn τ := by
  obtain ⟨u,v,h⟩ := h
  intro i hi j hj eq
  by_contra ne
  rcases lt_or_gt_of_ne ((clock_injective u).ne ne) with lt|gt
  · exact (h i hi j hj lt).ne (congrArg _ eq)
  exact (h j hj i hi gt).ne (congrArg _ eq.symm)

/-- It suffices to be injective and keep the circular betweenness relation. -/
theorem turns_of_between {X : Set (Fin n)} {τ : Fin n → Fin n} (pos : 0 < n) (inj : X.InjOn τ)
    (keep : ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, Between i j k → Between (τ i) (τ j) (τ k)) :
    Turns X τ := by
  rcases X.eq_empty_or_nonempty with rfl|⟨o,ho⟩
  · exact ⟨⟨0,pos⟩,⟨0,pos⟩,fun _ h => h.elim⟩
  -- Cut both cycles just before the same marked site.
  refine ⟨o,τ o,fun i hi j hj lt => ?_⟩
  have low (e : Fin n) (ne : τ o ≠ e) : clock (τ o) (τ o) < clock (τ o) e := by
    unfold clock
    split_ifs <;> omega
  by_cases io : i = o
  · subst i
    exact low _ (fun e => lt.ne (congrArg _ (inj ho hj e)))
  have b : Between o i j := by
    unfold clock at lt
    unfold Between
    split_ifs at lt <;> omega
  have c := keep o ho i hi j hj b
  unfold Between at c
  unfold clock
  split_ifs <;> omega

/-- List a finite set of sites from a given cut. -/
theorem listed (X : Finset (Fin n)) (u : Fin n) :
    ∃ x : Fin X.card → Fin n, StrictMono (clock u ∘ x) ∧ ∀ i, i ∈ X ↔ ∃ j, x j = i := by
  have card : (X.image (clock u)).card = X.card :=
    Finset.card_image_of_injective _ (clock_injective u)
  let f := (X.image (clock u)).orderEmbOfFin card
  have mem (j) : ∃ i ∈ X, clock u i = f j :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ card j)
  choose x hx eq using mem
  have fe : clock u ∘ x = f := funext eq
  refine ⟨x,fe ▸ f.strictMono,fun i => ⟨fun hi => ?_,?_⟩⟩
  · have r : clock u i ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
    obtain ⟨j,e⟩ := r
    exact ⟨j,clock_injective u ((eq j).trans e)⟩
  rintro ⟨j,rfl⟩
  exact hx j

/-- The same statement for a set of sites and a map preserving their order. -/
theorem shift (U : Channel G n d) {X : Finset (Fin n)} {τ : Fin n → Fin n}
    (t : Turns (X : Set (Fin n)) τ) (few : X.card ≤ m) (wide : 2*m ≤ n) (ha : 1 ≤ a)
    (long : a+rotateDepth m ≤ b) (bd : b ≤ d) :
    ∃ A, Shift U a b (X : Set (Fin n)) τ A := by
  obtain ⟨u,v,keep⟩ := t
  obtain ⟨x,mono,mem⟩ := listed X u
  have hx (j) : x j ∈ X := (mem _).mpr ⟨j,rfl⟩
  have inj : Function.Injective x := mono.injective.of_comp
  have my : StrictMono (clock v ∘ (τ ∘ x)) := fun i j ij => keep _ (hx i) _ (hx j) (mono ij)
  obtain ⟨A,conn,sub,start,stop,_,_,rim,dis⟩ := rotate U mono my (by omega) ha
    (by unfold rotateDepth at *; omega) bd
  -- Reindex by the sites themselves.
  let B (i : Fin n) : Set V := {z | ∃ j, x j = i ∧ z ∈ A j}
  have eq (j) : B (x j) = A j := by
    ext z
    exact ⟨fun ⟨k,e,m⟩ => inj e ▸ m,fun m => ⟨j,rfl,m⟩⟩
  have all {p : Fin n → Prop} (h : ∀ j, p (x j)) : ∀ i ∈ (X : Set (Fin n)), p i := by
    intro i hi
    obtain ⟨j,rfl⟩ := (mem i).mp hi
    exact h j
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · exact all fun j => by rw [eq]; exact conn j
  · exact all fun j => by rw [eq]; exact sub j
  · exact all fun j => by rw [eq]; exact start j
  · exact all fun j => by rw [eq]; exact stop j
  · exact all fun j => by rw [eq]; exact rim j
  refine all fun i => all fun j => fun ne => ?_
  rw [eq,eq]
  exact dis i j (fun e => ne (congrArg x e))

#print axioms rotate
#print axioms Turns.inj
#print axioms turns_of_between
#print axioms listed
#print axioms shift

end GNRS.Rotate
