import Proofs.Combinatorics.GNRSBendSurfaceTarget
import Proofs.Combinatorics.GNRSChordTarget

/-!
# Relabelling the marked sites of a chord pattern

A map τ between two rims rides on a family F when it preserves the
order of the marked sites of F, read from some cut u before and from
some cut v afterwards. Only marked sites matter. The other sites may be
sent anywhere, and τ need not be injective on them.

A pattern can be read from a cut different from u. The first marked
site after that cut has an image, and cutting the new rim there gives
the same linear order (`Rides.recut`). Hence matchings, transactions and
planar families are carried over, whatever cut they use.
-/

namespace GNRS.Bend

variable {n n' k q t : ℕ} {M N F : Family n} {τ : Fin n → Fin n'}
  {u o a b x y : Fin n} {v : Fin n'}

/-- Apply τ to every chord. This is only an abbreviation for the image. -/
abbrev relabel (τ : Fin n → Fin n') (F : Family n) : Family n' := F.image (·.image τ)

/-- The map τ preserves the order of the marked sites of F, read from
the cut u on the old rim and from the cut v on the new one. -/
def Rides (F : Family n) (τ : Fin n → Fin n') (u : Fin n) (v : Fin n') : Prop :=
  ∀ x y, Marked F x → Marked F y → clock u x < clock u y → clock v (τ x) < clock v (τ y)

theorem mem_relabel {p : Chord n'} : p ∈ relabel τ F ↔ ∃ q ∈ F, q.image τ = p :=
  Finset.mem_image

theorem relabel_mem {p : Chord n} (hp : p ∈ F) : p.image τ ∈ relabel τ F :=
  Finset.mem_image_of_mem _ hp

theorem relabel_pair (h : ({a,b} : Chord n) ∈ F) : ({τ a,τ b} : Chord n') ∈ relabel τ F := by
  have e : ({a,b} : Chord n).image τ = {τ a,τ b} := by
    rw [Finset.image_insert,Finset.image_singleton]
  exact e ▸ relabel_mem h

theorem marked_relabel {z : Fin n'} :
    Marked (relabel τ F) z ↔ ∃ x, Marked F x ∧ τ x = z := by
  constructor
  · rintro ⟨p,hp,hz⟩
    obtain ⟨q,hq,rfl⟩ := mem_relabel.mp hp
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hz
    exact ⟨x,⟨q,hq,hx⟩,e⟩
  rintro ⟨x,⟨q,hq,hx⟩,rfl⟩
  exact ⟨_,relabel_mem hq,Finset.mem_image_of_mem _ hx⟩

namespace Rides

theorem mono (h : Rides F τ u v) (sub : M ⊆ F) : Rides M τ u v :=
  fun x y hx hy => h x y (hx.mono sub) (hy.mono sub)

/-- A map that is increasing on the whole rim rides on every family. -/
theorem of_strictMono (h : StrictMono (clock v ∘ τ)) (F : Family n) (pos : 0 < n) :
    Rides F τ ⟨0,pos⟩ v := by
  intro x y _ _ lt
  apply h
  unfold clock at lt
  split_ifs at lt <;> simp_all [Fin.le_def]

variable (h : Rides F τ u v)
include h

theorem lt_iff (hx : Marked F x) (hy : Marked F y) :
    clock v (τ x) < clock v (τ y) ↔ clock u x < clock u y := by
  refine ⟨fun lt => ?_,h x y hx hy⟩
  rcases lt_trichotomy (clock u x) (clock u y) with c | c | c
  · exact c
  · rw [clock_injective u c] at lt
    exact (lt_irrefl _ lt).elim
  exact (lt.asymm (h y x hy hx c)).elim

theorem inj (hx : Marked F x) (hy : Marked F y) (e : τ x = τ y) : x = y := by
  rcases lt_trichotomy (clock u x) (clock u y) with c | c | c
  · exact ((h x y hx hy c).ne (congrArg _ e)).elim
  · exact clock_injective u c
  exact ((h y x hy hx c).ne (congrArg _ e.symm)).elim

theorem injOn : Set.InjOn τ {x | Marked F x} := fun _ hx _ hy e => h.inj hx hy e

/-- The cyclic order of marked sites does not mention a cut. -/
theorem between (ha : Marked F a) (hx : Marked F x) (hb : Marked F b) :
    Between (τ a) (τ x) (τ b) ↔ Between a x b := by
  rw [between_clock v,between_clock u,h.lt_iff ha hx,h.lt_iff hx hb,h.lt_iff hb ha]

/-- Any other cut o can be used on the old rim. On the new rim we cut
just before the image of the first marked site after o. -/
theorem recut (o : Fin n) : ∃ w, Rides F τ o w := by
  classical
  by_cases ex : (Finset.univ.filter (Marked F)).Nonempty
  · obtain ⟨m,hm,least⟩ := Finset.exists_min_image _ (clock o) ex
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hm least
    refine ⟨τ m,fun x y hx hy lt => ?_⟩
    have ym : m ≠ y := by
      rintro rfl
      exact lt.not_ge (least x hx)
    by_cases xm : m = x
    · subst xm
      exact (clock_min _ _).lt_of_ne ((clock_injective _).ne fun e => ym (h.inj hm hy e))
    have first : clock o m < clock o x :=
      (least x hx).lt_of_ne ((clock_injective o).ne xm)
    exact clock_lt_of_between
      ((h.between hm hx hy).mpr ((between_clock o).mpr (.inl ⟨first,lt⟩)))
  refine ⟨v,fun x _ hx _ _ => (ex ⟨x,by simpa using hx⟩).elim⟩

/-- Different chords have different images. -/
theorem chord_inj {p r : Chord n} (hp : p ∈ F) (hr : r ∈ F) (e : p.image τ = r.image τ) :
    p = r := by
  have aux : ∀ {p r : Chord n}, p ∈ F → r ∈ F → p.image τ = r.image τ → p ⊆ r := by
    intro p r hp hr e x hx
    have m := Finset.mem_image_of_mem τ hx
    rw [e] at m
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp m
    exact h.inj ⟨r,hr,hy⟩ ⟨p,hp,hx⟩ eq ▸ hy
  exact (aux hp hr e).antisymm (aux hr hp e.symm)

theorem card_relabel : (relabel τ F).card = F.card :=
  Finset.card_image_of_injOn fun _ hp _ hr e => h.chord_inj hp hr e

theorem matching (hm : Matching F) : Matching (relabel τ F) := by
  constructor
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_relabel.mp hp
    rw [Finset.card_image_of_injOn fun x hx y hy e => h.inj ⟨r,hr,hx⟩ ⟨r,hr,hy⟩ e]
    exact hm.two r hr
  intro p r hp' hr' x hx hy
  obtain ⟨p,hp,rfl⟩ := mem_relabel.mp hp'
  obtain ⟨r,hr,rfl⟩ := mem_relabel.mp hr'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hy
  have ab := h.inj ⟨r,hr,hb⟩ ⟨p,hp,ha⟩ e
  rw [hm.unique hp hr ha (ab ▸ hb)]

theorem planar (pl : Planar F) : Planar (relabel τ F) := by
  intro p hp' a ha' b hb' r hr' x hx' y hy'
  obtain ⟨p,hp,rfl⟩ := mem_relabel.mp hp'
  obtain ⟨r,hr,rfl⟩ := mem_relabel.mp hr'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy'
  rw [h.between ⟨p,hp,ha⟩ ⟨r,hr,hx⟩ ⟨p,hp,hb⟩,h.between ⟨p,hp,hb⟩ ⟨r,hr,hy⟩ ⟨p,hp,ha⟩]
  exact pl p hp a ha b hb r hr x hx y hy

/-- The second bank starts at the image of its first marked site. If it
has no marked site then no chord could join two different sites. -/
theorem transaction (tr : Transaction F) : Transaction (relabel τ F) := by
  classical
  obtain ⟨s,t,banks⟩ := tr
  obtain ⟨w,hw⟩ := h.recut s
  have back : ∀ c : Fin n',
      (∀ z, Marked F z → (clock w (τ z) < clock w c ↔ clock s z < clock s t)) →
      Banks (relabel τ F) w c := by
    intro c hc p hp' a ha' b hb' ne
    obtain ⟨p,hp,rfl⟩ := mem_relabel.mp hp'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb'
    rw [split_clock,hc a ⟨p,hp,ha⟩,hc b ⟨p,hp,hb⟩,← split_clock]
    exact banks p hp a ha b hb fun e => ne (congrArg τ e)
  by_cases ex : (Finset.univ.filter fun z => Marked F z ∧ clock s t ≤ clock s z).Nonempty
  · obtain ⟨m,hm,least⟩ := Finset.exists_min_image _ (clock s) ex
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hm least
    refine ⟨w,τ m,back _ fun z hz => ?_⟩
    rw [hw.lt_iff hz hm.1]
    constructor
    · intro lt
      by_contra no
      exact lt.not_ge (least z ⟨hz,not_lt.mp no⟩)
    exact fun lt => lt.trans_le hm.2
  have early : ∀ z, Marked F z → clock s z < clock s t := by
    intro z hz
    by_contra no
    exact ex ⟨z,by simpa using ⟨hz,not_lt.mp no⟩⟩
  refine ⟨w,w,?_⟩
  intro p hp' a ha' b hb' ne
  obtain ⟨p,hp,rfl⟩ := mem_relabel.mp hp'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb'
  have sp := split_clock.mp (banks p hp a ha b hb fun e => ne (congrArg τ e))
  exact (sp.mp (early a ⟨p,hp,ha⟩) (early b ⟨p,hp,hb⟩)).elim

#print axioms of_strictMono
#print axioms recut
#print axioms card_relabel
#print axioms matching
#print axioms planar
#print axioms transaction

end Rides
end GNRS.Bend
