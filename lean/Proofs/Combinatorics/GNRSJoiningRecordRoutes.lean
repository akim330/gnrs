import Proofs.Combinatorics.GNRSLiftTail
import Proofs.Combinatorics.GNRSSurgeryState
import Proofs.Combinatorics.GNRSJoiningOrder

/-!
# Prolonging a strip between two rings

The two ends of a bar may lie on different rows of the parent, since the
two rings of the second strip start at different rows. Each end is
continued along its own column to the common row e. The result is a
family of routes on the gates of that row.

Two families of routes are routes together when their reserves are
disjoint.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u}

section Together
variable {G : SimpleGraph V} {S : Set V} {n : ℕ} {f : Fin n → V} {F₁ F₂ : Family n}
  {B₁ B₂ : Chord n → Set V}

/-- Use the first reserves on the first family and the others elsewhere. -/
def together (F : Family n) (B₁ B₂ : Chord n → Set V) (p : Chord n) : Set V :=
  if p ∈ F then B₁ p else B₂ p

theorem together_left {p : Chord n} (h : p ∈ F₁) : together F₁ B₁ B₂ p = B₁ p := ite_eq_left h

theorem together_right {p : Chord n} (h : p ∉ F₁) : together F₁ B₁ B₂ p = B₂ p := ite_eq_right h

theorem routes_together (r₁ : Ear.Routes G S f F₁ B₁) (r₂ : Ear.Routes G S f F₂ B₂)
    (apart : ∀ p ∈ F₂, p ∉ F₁) (dis : ∀ p ∈ F₁, ∀ q ∈ F₂, Disjoint (B₁ p) (B₂ q)) :
    Ear.Routes G S f (F₁ ∪ F₂) (together F₁ B₁ B₂) := by
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rw [together_left h]
      exact r₁.route p h
    rw [together_right (apart p h)]
    exact r₂.route p h
  intro p hp q hq ne
  rcases Finset.mem_union.mp hp with h | h <;> rcases Finset.mem_union.mp hq with k | k
  · rw [together_left h,together_left k]
    exact r₁.disjoint p h q k ne
  · rw [together_left h,together_right (apart q k)]
    exact dis p h q k
  · rw [together_right (apart p h),together_left k]
    exact (dis q k p h).symm
  rw [together_right (apart p h),together_right (apart q k)]
  exact r₂.disjoint p h q k ne

end Together

theorem paired_inj {n κ : ℕ} {X Y : Fin κ → Fin n} (hX : Function.Injective X)
    (ne : ∀ i j, X i ≠ Y j) {i j : Fin κ} (eq : ({X i,Y i} : Chord n) = {X j,Y j}) : i = j := by
  have m : X i ∈ ({X j,Y j} : Chord n) := eq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp m with h | h
  · exact hX h
  exact (ne i j (Finset.mem_singleton.mp h)).elim

variable [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V} {n d e κ s₀ s₁ : ℕ}

/-- Disjoint connected sets, prolonged at both ends along columns which
start at rows s₀ and s₁, are routes on the gates of row e. -/
theorem Active.prolong (a : Active E T Z M n d) {D : Column.Rotation a.P}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    (o : Oriented a.U e l) (ed : e ≤ d) (low₀ : s₀ < e) (low₁ : s₁ < e)
    {X Y : Fin κ → Fin n} (hX : Function.Injective X) (hY : Function.Injective Y)
    (ne : ∀ i j, X i ≠ Y j) {L : Fin κ → Set V}
    (conn : ∀ t, ((internal E T).induce (L t)).Connected) (off : ∀ t, Disjoint (L t) l.core)
    (dis : ∀ t t', t ≠ t' → Disjoint (L t) (L t'))
    (hit₀ : ∀ t, (L t ∩ a.U.privatePath s₀ e (X t)).Nonempty)
    (hit₁ : ∀ t, (L t ∩ a.U.privatePath s₁ e (Y t)).Nonempty)
    (miss₀ : ∀ t t', t ≠ t' → Disjoint (L t) (a.U.privatePath s₀ e (X t')))
    (miss₁ : ∀ t t', t ≠ t' → Disjoint (L t) (a.U.privatePath s₁ e (Y t'))) :
    ∃ B : Chord n → Set V,
      (∀ t, B {X t,Y t} = L t ∪ a.U.privatePath s₀ e (X t) ∪ a.U.privatePath s₁ e (Y t)) ∧
      Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) (paired X Y) B := by
  have one : 1 ≤ e := by omega
  -- The first row used on each column. Unused columns keep only the gate.
  let st (i : Fin n) : ℕ := if ∃ t, i = X t then s₀ else if ∃ t, i = Y t then s₁ else e
  have stX (t) : st (X t) = s₀ := ite_eq_left ⟨t,rfl⟩
  have stY (t) : st (Y t) = s₁ :=
    (ite_eq_right fun ⟨i,h⟩ => ne i t h.symm).trans (ite_eq_left ⟨t,rfl⟩)
  have other (i) (h₀ : ¬ ∃ t, i = X t) (h₁ : ¬ ∃ t, i = Y t) :
      a.U.privatePath (st i) e i = {a.U.stop (e-1) i} := by
    have eq : st i = e := (ite_eq_right h₀).trans (ite_eq_right h₁)
    rw [eq]
    ext x
    constructor
    · rintro (h | ⟨r,lo,hi,_⟩)
      · exact h
      omega
    exact .inl
  let C (i : Fin n) : Set V := a.U.privatePath (st i) e i
  let B₀ (p : Chord n) : Set V := ⋃ t, ⋃ (_ : p = {X t,Y t}), L t
  have B₀t (t) : B₀ {X t,Y t} = L t := by
    ext z
    simp only [B₀,Set.mem_iUnion]
    constructor
    · rintro ⟨i,eq,m⟩
      rwa [paired_inj hX ne eq]
    exact fun m => ⟨t,rfl,m⟩
  have each {Q : Chord n → Prop} (H : ∀ t, Q {X t,Y t}) : ∀ p ∈ paired X Y, Q p := by
    intro p m
    obtain ⟨t,rfl⟩ := mem_paired.mp m
    exact H t
  have gate (i) : a.U.stop (e-1) i ∈ l.core := a.gate_core l one ed i
  have same : relabel id (paired X Y) = paired X Y := by
    ext p
    rw [mem_relabel]
    simp
  refine ⟨extended C id B₀,fun t => ?_,?_⟩
  · have eq : Finset.univ.filter (id · ∈ ({X t,Y t} : Chord n)) = {X t,Y t} := by
      ext i
      simp
    rw [extended,eq,B₀t,Set.union_assoc]
    congr 1
    simp only [Finset.mem_insert,Finset.mem_singleton,Set.iUnion_iUnion_eq_or_left,
      Set.iUnion_iUnion_eq_left,C,stX,stY]
  rw [← same]
  refine extend Function.injective_id (paired_matching hX hY ne) (each fun t => ?_)
    (each fun t => ?_) (each fun t => each fun t' h => ?_) (each fun t i m => ?_)
    (fun i => a.arm_region o ed (st i) i) (fun i => ?_)
    (fun i j h => private_apart a.U one ed h) (fun i j => private_gate a.U one ed)
    (each fun t i m => ?_) (each fun t i m => ?_)
  · rw [B₀t]
    exact fun z m => .inl (Set.disjoint_left.mp (off t) m)
  · rw [B₀t]
    exact conn t
  · rw [B₀t,B₀t]
    exact dis t t' fun eq => h (eq ▸ rfl)
  · rw [B₀t] at m
    exact Set.disjoint_left.mp (off t) m (gate i)
  · by_cases h₀ : ∃ t, i = X t
    · obtain ⟨t,rfl⟩ := h₀
      exact a.arm_conn (by rw [stX]; exact low₀) ed _
    by_cases h₁ : ∃ t, i = Y t
    · obtain ⟨t,rfl⟩ := h₁
      exact a.arm_conn (by rw [stY]; exact low₁) ed _
    rw [show C i = _ from other i h₀ h₁]
    exact point _ _
  · rw [B₀t]
    rcases Finset.mem_insert.mp m with rfl | m
    · simpa only [C,stX] using hit₀ t
    rw [Finset.mem_singleton.mp m]
    simpa only [C,stY] using hit₁ t
  rw [B₀t]
  by_cases h₀ : ∃ t, i = X t
  · obtain ⟨t',rfl⟩ := h₀
    have := miss₀ t t' fun eq => m (eq ▸ Finset.mem_insert_self _ _)
    simpa only [C,stX] using this
  by_cases h₁ : ∃ t, i = Y t
  · obtain ⟨t',rfl⟩ := h₁
    have := miss₁ t t' fun eq =>
      m (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simpa only [C,stY] using this
  rw [show C i = _ from other i h₀ h₁]
  exact Set.disjoint_singleton_right.mpr fun m => Set.disjoint_left.mp (off t) m (gate i)

#print axioms together_left
#print axioms together_right
#print axioms routes_together
#print axioms paired_inj
#print axioms Active.prolong

end GNRS.Tiles
