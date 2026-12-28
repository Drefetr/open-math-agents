import SortedSchedule00
import SortedSchedule01
import SortedSchedule02
import SortedSchedule03
import SortedSchedule04
import SortedSchedule05
import SortedSchedule06
import SortedSchedule07
import SortedSchedule08
import SortedSchedule09
import SortedSchedule10
import SortedSchedule11
import SortedSchedule12
import SortedSchedule13
import SortedSchedule14
import SortedSchedule15
import SortedSchedule16
import SortedSchedule17
import SortedSchedule18
import SortedSchedule19
import SortedSchedule20
import SortedSchedule21

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

theorem rejects (support : ∀ r ∈ catalog, r.valid) :
    ∀ v ∈ blocked, Rejected v := by
  rw [show blocked = [
  case1,case2,case3,case4,case5,case6,case7,case8,case9,case11,case12,case13,
  case14,case15,case16,case17,case18,case19,case21,case22,case23,case24,case25,case26,
  case27,case29,case30,case31,case32,case33,case34,case35,case37,case38,case39,case40,
  case41,case42,case43,case44,case45,case46,case47,case48,case49,case51,case52,case53,
  case54,case55,case57,case58,case59,case60,case62,case63,case64,case66,case67,case69,
  case70,case72,case73,case74,case75,case76,case77,case78,case79,case81,case82,case83,
  case84,case85,case86,case87,case88,case89,case90,case91,case92,case93,case94,case95,
  case96,case97,case98,case99,case100,case101,case102,case103,case104,case105,case106,case108,
  case109,case110,case111,case113,case114,case115,case117,case118,case119,case120,case121] by rfl]
  simp only [List.forall_mem_cons]
  exact ⟨
    ⟨_,_,selectedValid support refs1,passes1⟩,
    ⟨_,_,selectedValid support refs2,passes2⟩,
    ⟨_,_,selectedValid support refs3,passes3⟩,
    ⟨_,_,selectedValid support refs4,passes4⟩,
    ⟨_,_,selectedValid support refs5,passes5⟩,
    ⟨_,_,selectedValid support refs6,passes6⟩,
    ⟨_,_,selectedValid support refs7,passes7⟩,
    ⟨_,_,selectedValid support refs8,passes8⟩,
    ⟨_,_,selectedValid support refs9,passes9⟩,
    ⟨_,_,selectedValid support refs11,passes11⟩,
    ⟨_,_,selectedValid support refs12,passes12⟩,
    ⟨_,_,selectedValid support refs13,passes13⟩,
    ⟨_,_,selectedValid support refs14,passes14⟩,
    ⟨_,_,selectedValid support refs15,passes15⟩,
    ⟨_,_,selectedValid support refs16,passes16⟩,
    ⟨_,_,selectedValid support refs17,passes17⟩,
    ⟨_,_,selectedValid support refs18,passes18⟩,
    ⟨_,_,selectedValid support refs19,passes19⟩,
    ⟨_,_,selectedValid support refs21,passes21⟩,
    ⟨_,_,selectedValid support refs22,passes22⟩,
    ⟨_,_,selectedValid support refs23,passes23⟩,
    ⟨_,_,selectedValid support refs24,passes24⟩,
    ⟨_,_,selectedValid support refs25,passes25⟩,
    ⟨_,_,selectedValid support refs26,passes26⟩,
    ⟨_,_,selectedValid support refs27,passes27⟩,
    ⟨_,_,selectedValid support refs29,passes29⟩,
    ⟨_,_,selectedValid support refs30,passes30⟩,
    ⟨_,_,selectedValid support refs31,passes31⟩,
    ⟨_,_,selectedValid support refs32,passes32⟩,
    ⟨_,_,selectedValid support refs33,passes33⟩,
    ⟨_,_,selectedValid support refs34,passes34⟩,
    ⟨_,_,selectedValid support refs35,passes35⟩,
    ⟨_,_,selectedValid support refs37,passes37⟩,
    ⟨_,_,selectedValid support refs38,passes38⟩,
    ⟨_,_,selectedValid support refs39,passes39⟩,
    ⟨_,_,selectedValid support refs40,passes40⟩,
    ⟨_,_,selectedValid support refs41,passes41⟩,
    ⟨_,_,selectedValid support refs42,passes42⟩,
    ⟨_,_,selectedValid support refs43,passes43⟩,
    ⟨_,_,selectedValid support refs44,passes44⟩,
    ⟨_,_,selectedValid support refs45,passes45⟩,
    ⟨_,_,selectedValid support refs46,passes46⟩,
    ⟨_,_,selectedValid support refs47,passes47⟩,
    ⟨_,_,selectedValid support refs48,passes48⟩,
    ⟨_,_,selectedValid support refs49,passes49⟩,
    ⟨_,_,selectedValid support refs51,passes51⟩,
    ⟨_,_,selectedValid support refs52,passes52⟩,
    ⟨_,_,selectedValid support refs53,passes53⟩,
    ⟨_,_,selectedValid support refs54,passes54⟩,
    ⟨_,_,selectedValid support refs55,passes55⟩,
    ⟨_,_,selectedValid support refs57,passes57⟩,
    ⟨_,_,selectedValid support refs58,passes58⟩,
    ⟨_,_,selectedValid support refs59,passes59⟩,
    ⟨_,_,selectedValid support refs60,passes60⟩,
    ⟨_,_,selectedValid support refs62,passes62⟩,
    ⟨_,_,selectedValid support refs63,passes63⟩,
    ⟨_,_,selectedValid support refs64,passes64⟩,
    ⟨_,_,selectedValid support refs66,passes66⟩,
    ⟨_,_,selectedValid support refs67,passes67⟩,
    ⟨_,_,selectedValid support refs69,passes69⟩,
    ⟨_,_,selectedValid support refs70,passes70⟩,
    ⟨_,_,selectedValid support refs72,passes72⟩,
    ⟨_,_,selectedValid support refs73,passes73⟩,
    ⟨_,_,selectedValid support refs74,passes74⟩,
    ⟨_,_,selectedValid support refs75,passes75⟩,
    ⟨_,_,selectedValid support refs76,passes76⟩,
    ⟨_,_,selectedValid support refs77,passes77⟩,
    ⟨_,_,selectedValid support refs78,passes78⟩,
    ⟨_,_,selectedValid support refs79,passes79⟩,
    ⟨_,_,selectedValid support refs81,passes81⟩,
    ⟨_,_,selectedValid support refs82,passes82⟩,
    ⟨_,_,selectedValid support refs83,passes83⟩,
    ⟨_,_,selectedValid support refs84,passes84⟩,
    ⟨_,_,selectedValid support refs85,passes85⟩,
    ⟨_,_,selectedValid support refs86,passes86⟩,
    ⟨_,_,selectedValid support refs87,passes87⟩,
    ⟨_,_,selectedValid support refs88,passes88⟩,
    ⟨_,_,selectedValid support refs89,passes89⟩,
    ⟨_,_,selectedValid support refs90,passes90⟩,
    ⟨_,_,selectedValid support refs91,passes91⟩,
    ⟨_,_,selectedValid support refs92,passes92⟩,
    ⟨_,_,selectedValid support refs93,passes93⟩,
    ⟨_,_,selectedValid support refs94,passes94⟩,
    ⟨_,_,selectedValid support refs95,passes95⟩,
    ⟨_,_,selectedValid support refs96,passes96⟩,
    ⟨_,_,selectedValid support refs97,passes97⟩,
    ⟨_,_,selectedValid support refs98,passes98⟩,
    ⟨_,_,selectedValid support refs99,passes99⟩,
    ⟨_,_,selectedValid support refs100,passes100⟩,
    ⟨_,_,selectedValid support refs101,passes101⟩,
    ⟨_,_,selectedValid support refs102,passes102⟩,
    ⟨_,_,selectedValid support refs103,passes103⟩,
    ⟨_,_,selectedValid support refs104,passes104⟩,
    ⟨_,_,selectedValid support refs105,passes105⟩,
    ⟨_,_,selectedValid support refs106,passes106⟩,
    ⟨_,_,selectedValid support refs108,passes108⟩,
    ⟨_,_,selectedValid support refs109,passes109⟩,
    ⟨_,_,selectedValid support refs110,passes110⟩,
    ⟨_,_,selectedValid support refs111,passes111⟩,
    ⟨_,_,selectedValid support refs113,passes113⟩,
    ⟨_,_,selectedValid support refs114,passes114⟩,
    ⟨_,_,selectedValid support refs115,passes115⟩,
    ⟨_,_,selectedValid support refs117,passes117⟩,
    ⟨_,_,selectedValid support refs118,passes118⟩,
    ⟨_,_,selectedValid support refs119,passes119⟩,
    ⟨_,_,selectedValid support refs120,passes120⟩,
    ⟨_,_,selectedValid support refs121,passes121⟩,
    by simp⟩

theorem impossibleSingle (support : ∀ r ∈ catalog, r.valid)
    {v : Point} {h a X Z : ℕ} {D L U sharp} (bad : v ∈ blocked) (hx : v.bound ≤ X)
    (p : Single v.pair v.flags h a X Z D L U sharp) : False :=
  blockedSingle (rejects support v bad) hx p

#print axioms rejects
#print axioms impossibleSingle
end Erdos151.Cap21.Limit.Sorted
