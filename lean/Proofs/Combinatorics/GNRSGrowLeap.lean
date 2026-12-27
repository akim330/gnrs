import Proofs.Combinatorics.GNRSGrowRelabel

/-!
# Leaps under relabelling and under enlarging the base

A chord p of F separates two marked sites exactly when its image
separates their images. Distinct chords stay distinct, so the leap
distance between marked sites is unchanged and leaps are carried over
with the same number of jumps and the same separation.

The distance also grows with the base family. Consequently extra
parallel chords can be added to the base of a leap without checking
the old jumps again.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend

variable {n n' k l : ℕ} {P P' Q F : Family n} {τ : Fin n → Fin n'}
  {u x y : Fin n} {v : Fin n'}

/-- A larger base family separates at least as much. -/
theorem leapDistance_mono (sub : P ⊆ P') (x y : Fin n) :
    leapDistance P x y ≤ leapDistance P' x y :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

theorem leapDistance_comm (P : Family n) (x y : Fin n) :
    leapDistance P x y = leapDistance P y x := by
  have aux : ∀ p : Chord n, ∀ x y, Separates p x y → Separates p y x :=
    fun p x y ⟨a,ha,b,hb,h₁,h₂⟩ => ⟨b,hb,a,ha,h₂,h₁⟩
  unfold leapDistance
  rw [Finset.filter_congr fun p _ => ⟨aux p x y,aux p y x⟩]

namespace Rides

variable (h : Rides F τ u v)
include h

theorem separates {p : Chord n} (hp : p ∈ F) (hx : Marked F x) (hy : Marked F y) :
    Separates (p.image τ) (τ x) (τ y) ↔ Separates p x y := by
  constructor
  · rintro ⟨a,ha',b,hb',h₁,h₂⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb'
    exact ⟨a,ha,b,hb,(h.between hx ⟨p,hp,ha⟩ hy).mp h₁,(h.between hy ⟨p,hp,hb⟩ hx).mp h₂⟩
  rintro ⟨a,ha,b,hb,h₁,h₂⟩
  exact ⟨τ a,Finset.mem_image_of_mem _ ha,τ b,Finset.mem_image_of_mem _ hb,
    (h.between hx ⟨p,hp,ha⟩ hy).mpr h₁,(h.between hy ⟨p,hp,hb⟩ hx).mpr h₂⟩

theorem leapDistance_eq (sub : P ⊆ F) (hx : Marked F x) (hy : Marked F y) :
    leapDistance (relabel τ P) (τ x) (τ y) = leapDistance P x y := by
  unfold leapDistance relabel
  rw [Finset.filter_image,
    Finset.filter_congr fun p hp => h.separates (sub hp) hx hy]
  exact Finset.card_image_of_injOn fun p hp r hr e =>
    h.chord_inj (sub (Finset.mem_filter.mp hp).1) (sub (Finset.mem_filter.mp hr).1) e

end Rides

/-- A leap is carried over with the same parameters. -/
theorem Rides.leap (h : Rides (P ∪ Q) τ u v) (lp : Leap P Q k l) :
    Leap (relabel τ P) (relabel τ Q) k l := by
  have hP : P ⊆ P ∪ Q := Finset.subset_union_left
  have hQ : Q ⊆ P ∪ Q := Finset.subset_union_right
  refine ⟨?_,?_,(h.mono hP).transaction lp.transaction,(h.mono hP).planar lp.planar,
    (h.mono hQ).card_relabel.trans lp.card,?_,?_⟩
  · rw [relabel,relabel,← Finset.image_union]
    exact h.matching lp.matching
  · rw [Finset.disjoint_left]
    intro r hp' hq
    obtain ⟨p,hp,rfl⟩ := mem_relabel.mp hp'
    obtain ⟨q,hq,e⟩ := mem_relabel.mp hq
    have eq := h.chord_inj (hQ hq) (hP hp) e
    exact Finset.disjoint_left.mp lp.disjoint hp (eq ▸ hq)
  · intro r hr x hx' y hy' ne
    obtain ⟨q,hq,rfl⟩ := mem_relabel.mp hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy'
    rw [h.leapDistance_eq hP ⟨q,hQ hq,hx⟩ ⟨q,hQ hq,hy⟩]
    exact lp.long q hq x hx y hy fun e => ne (congrArg τ e)
  obtain ⟨t,ht,far⟩ := lp.major
  -- The major end of the image chord is the image of the major end.
  let s (r : Chord n') : Fin n' :=
    if e : ∃ q ∈ Q, q.image τ = r then τ (t e.choose) else v
  have hs : ∀ q ∈ Q, s (q.image τ) = τ (t q) := by
    intro q hq
    have e : ∃ r ∈ Q, r.image τ = q.image τ := ⟨q,hq,rfl⟩
    have eq := h.chord_inj (hQ e.choose_spec.1) (hQ hq) e.choose_spec.2
    simp only [s,dite_eq_left e]
    rw [eq]
  refine ⟨s,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_relabel.mp hr
    rw [hs q hq]
    exact Finset.mem_image_of_mem _ (ht q hq)
  intro r₁ h₁' r₂ h₂' ne
  obtain ⟨q₁,h₁,rfl⟩ := mem_relabel.mp h₁'
  obtain ⟨q₂,h₂,rfl⟩ := mem_relabel.mp h₂'
  rw [hs q₁ h₁,hs q₂ h₂,
    h.leapDistance_eq hP ⟨q₁,hQ h₁,ht q₁ h₁⟩ ⟨q₂,hQ h₂,ht q₂ h₂⟩]
  exact far q₁ h₁ q₂ h₂ fun e => ne (congrArg _ e)

#print axioms leapDistance_mono
#print axioms leapDistance_comm
#print axioms Rides.separates
#print axioms Rides.leapDistance_eq
#print axioms Rides.leap

end GNRS.Bend
