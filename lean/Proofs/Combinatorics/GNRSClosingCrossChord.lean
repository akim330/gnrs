import Proofs.Combinatorics.GNRSBendPlanar
import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# Two crossing chords on each side of a planar band

Take a crooked matching and a planar band in it. Suppose that a chord
with an end on one side of the band has both ends on that side. Then two
chords of that side cross. Otherwise start with the last chord of the
band next to that side. It cuts off marked sites, since no chord of a
crooked matching is peripheral. A chord there is not crossed at all and
again cuts off marked sites, and so on.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend

variable {n k : ℕ} {M : Family n} {v : Fin n}

/-- The chords p and q cross, with the ends of p at a and c and those of
q at b and d, in this order from the cut v. -/
structure Crosses (M : Family n) (v : Fin n) (p q : Chord n) (a b c d : Fin n) : Prop where
  left : p ∈ M
  right : q ∈ M
  ne : p ≠ q
  pa : a ∈ p
  pc : c ∈ p
  qb : b ∈ q
  qd : d ∈ q
  ab : clock v a < clock v b
  bc : clock v b < clock v c
  cd : clock v c < clock v d

/-- A crossed chord gives four ends in order, for any cut v. -/
theorem Matching.crossed (h : Matching M) {p : Chord n} (hp : p ∈ M) (no : ¬ Uncrossed M p) :
    ∃ a b x y q, a ∈ p ∧ b ∈ p ∧ x ∈ q ∧ y ∈ q ∧ q ∈ M ∧ Between a x b ∧ Between b y a ∧
      ∃ s t w z, (Crosses M v p q s t w z ∨ Crosses M v q p s t w z) ∧
        ∀ u ∈ [s,t,w,z], u ∈ [a,b,x,y] := by
  unfold Uncrossed at no
  push Not at no
  obtain ⟨a,ha,b,hb,q,hq,x,hx,y,hy,axb,bya⟩ := no
  have ne : p ≠ q := by
    rintro rfl
    obtain ⟨c,d,_,e⟩ := Finset.card_eq_two.mp (h.two p hp)
    have := axb.distinct
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at ha hb hx
    grind
  refine ⟨a,b,x,y,q,ha,hb,hx,hy,hq,axb,bya,?_⟩
  have i := (between_clock v).mp axb
  have j := (between_clock v).mp bya
  have cases : (clock v a < clock v x ∧ clock v x < clock v b ∧ clock v b < clock v y) ∨
      (clock v x < clock v b ∧ clock v b < clock v y ∧ clock v y < clock v a) ∨
      (clock v b < clock v y ∧ clock v y < clock v a ∧ clock v a < clock v x) ∨
      (clock v y < clock v a ∧ clock v a < clock v x ∧ clock v x < clock v b) := by omega
  rcases cases with ⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩
  · exact ⟨a,x,b,y,.inl ⟨hp,hq,ne,ha,hb,hx,hy,r,s,t⟩,by simp⟩
  · exact ⟨x,b,y,a,.inr ⟨hq,hp,ne.symm,hx,hy,hb,ha,r,s,t⟩,by simp⟩
  · exact ⟨b,y,a,x,.inl ⟨hp,hq,ne,hb,ha,hy,hx,r,s,t⟩,by simp⟩
  exact ⟨y,a,x,b,.inr ⟨hq,hp,ne.symm,hy,hx,ha,hb,r,s,t⟩,by simp⟩

/-- Two chords cross on one side of a chord with ends at times l < r. For
In = True the side lies between these times, otherwise it is outside. -/
theorem Crooked.side_cross (h : Crooked M) {o e : Fin n} (chord : ({o,e} : Chord n) ∈ M)
    (oe : clock v o < clock v e) (In : Prop) {Side : Fin n → Prop}
    (side : ∀ x, Side x ↔ (In ∧ clock v o < clock v x ∧ clock v x < clock v e) ∨
      (¬ In ∧ (clock v x < clock v o ∨ clock v e < clock v x)))
    (same : ∀ p ∈ M, ∀ x ∈ p, Side x → ∀ y ∈ p, Side y) :
    ∃ p q a b c d, Crosses M v p q a b c d ∧ ∀ u ∈ [a,b,c,d], Side u := by
  by_contra none
  let Hot (p : Chord n) : Prop := ∃ x ∈ p, ¬ Side x
  -- One of the two arcs between sites of the side stays on the side.
  have arc {a b : Fin n} (ha : Side a) (hb : Side b) :
      (∀ x, Between a x b → Side x) ∨ ∀ x, Between b x a → Side x := by
    rw [side] at ha hb
    by_cases i : In
    · simp only [i,true_and,not_true_eq_false,false_and,or_false] at ha hb
      rcases le_total (clock v a) (clock v b) with l|l
      · left
        intro x m
        rw [side]
        have := (between_clock v).mp m
        exact .inl ⟨i,by omega⟩
      right
      intro x m
      rw [side]
      have := (between_clock v).mp m
      exact .inl ⟨i,by omega⟩
    simp only [i,false_and,not_false_eq_true,true_and,false_or] at ha hb
    by_cases l : (clock v b < clock v o ∧ clock v a < clock v b) ∨
        (clock v e < clock v a ∧ clock v a < clock v b) ∨
        (clock v e < clock v a ∧ clock v b < clock v o)
    · left
      intro x m
      rw [side]
      have := (between_clock v).mp m
      exact .inr ⟨i,by omega⟩
    right
    intro x m
    rw [side]
    have := (between_clock v).mp m
    exact .inr ⟨i,by omega⟩
  have quiet : ∀ p ∈ M, ¬ Hot p → Uncrossed M p := by
    intro p hp cold
    by_contra bad
    obtain ⟨a,b,x,y,q,ha,hb,hx,hy,hq,axb,bya,s,t,w,z,cross,mem⟩ :=
      h.toMatching.crossed (v := v) hp bad
    have on {u} (hu : u ∈ p) : Side u := by_contra fun m => cold ⟨u,hu,m⟩
    have both : Side x ∧ Side y := by
      rcases arc (on ha) (on hb) with f|f
      · exact ⟨f x axb,same q hq x hx (f x axb) y hy⟩
      exact ⟨same q hq y hy (f y bya) x hx,f y bya⟩
    have all : ∀ u ∈ [s,t,w,z], Side u := by
      intro u hu
      have := mem u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl|rfl|rfl|rfl
      exacts [on ha,on hb,both.1,both.2]
    exact none (cross.elim (fun c => ⟨p,q,s,t,w,z,c,all⟩) fun c => ⟨q,p,s,t,w,z,c,all⟩)
  -- The chord oe cuts off a site of the side.
  have ne : o ≠ e := fun x => by simp [x] at oe
  obtain ⟨z,⟨p,hp,hz⟩,sz⟩ : ∃ z, Marked M z ∧ Side z := by
    by_cases i : In
    · obtain ⟨z,m,t⟩ := h.nonperipheral _ chord o (by simp) e (by simp) ne
      refine ⟨z,m,(side z).mpr (.inl ⟨i,?_⟩)⟩
      exact (between_clock_of_lt oe).mp t
    obtain ⟨z,m,t⟩ := h.nonperipheral _ chord e (by simp) o (by simp) ne.symm
    refine ⟨z,m,(side z).mpr (.inr ⟨i,?_⟩)⟩
    have := (between_clock v).mp t
    omega
  have all := same p hp z hz sz
  have cold : ¬ Hot p := fun ⟨x,hx,no⟩ => no (all x hx)
  obtain ⟨a,b,ab,ep⟩ := Finset.card_eq_two.mp (h.two p hp)
  have ha : a ∈ p := by simp [ep]
  have hb : b ∈ p := by simp [ep]
  have finish {a b} (ha : a ∈ p) (hb : b ∈ p) (ab : a ≠ b)
      (f : ∀ x, Between a x b → Side x) : False := by
    obtain ⟨q,hq,⟨y,hy,no⟩,x,hx,m⟩ := h.hot_inside quiet hp cold ha hb ab
    exact no (same q hq x hx (f x m) y hy)
  exact (arc (all a ha) (all b hb)).elim (finish ha hb ab) (finish hb ha ab.symm)

section Band
open Tiles
variable (R : Row M v k) (down : R.Down) (pos : 0 < k)
include down pos

/-- The inner side of the band, seen from its last chord. -/
theorem amid_iff (x : Fin n) : Amid v R x ↔
    clock v (R.x ⟨k-1,by omega⟩) < clock v x ∧ clock v x < clock v (R.y ⟨k-1,by omega⟩) := by
  refine ⟨fun h => h _,fun h t => ?_⟩
  have le : t ≤ ⟨k-1,by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  exact ⟨(R.first.monotone le).trans_lt h.1,h.2.trans_le (StrictAnti.antitone down le)⟩

/-- The outer side of the band, seen from its first chord. -/
theorem before_iff (x : Fin n) : Before v R x ↔
    clock v x < clock v (R.x ⟨0,pos⟩) ∨ clock v (R.y ⟨0,pos⟩) < clock v x := by
  refine ⟨fun h => h.imp (fun f => f _) fun f => f _,fun h => h.imp (fun f t => ?_) fun f t => ?_⟩
  · exact f.trans_le (R.first.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  exact (StrictAnti.antitone down (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_lt f

end Band

#print axioms Crosses
#print axioms Matching.crossed
#print axioms Crooked.side_cross
#print axioms amid_iff
#print axioms before_iff
end GNRS.Bend
