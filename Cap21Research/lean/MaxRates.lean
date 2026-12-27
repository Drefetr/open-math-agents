import MaxSchedule

namespace Erdos151.Cap21.Limit.Maximum
open MaxScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def r0 : Affine := ⟨-20,6,false,-7605556749,0,1052991474,65707921,0,129549295⟩
def r1 : Affine := ⟨-20,6,false,-7951642062,0,482828890,447026099,0,326251426⟩
def r2 : Affine := ⟨7,9,false,-9399352026,0,416014350,0,0,283633751⟩
def r3 : Affine := ⟨7,9,false,-9909265731,0,954832190,223019401,0,188900874⟩
def r4 : Affine := ⟨7,9,false,224623201,-6828135240,688136920,0,0,338279942⟩
def r5 : Affine := ⟨10,10,false,12033663496,0,1254085200,339157488,-750275149,320076783⟩
def r6 : Affine := ⟨10,10,false,16737182528,0,0,485906439,-671738314,260048415⟩
def r7 : Affine := ⟨10,10,false,3270093951,859206184,760189664,97592579,-532861302,214980760⟩
def r8 : Affine := ⟨10,10,false,5400476598,0,1008859568,149195141,-434106037,148571942⟩
def r9 : Affine := ⟨10,10,false,5184548191,0,1002205648,147605278,-433845541,185201403⟩
def r10 : Affine := ⟨10,10,false,-16397802689,1602601374,0,0,0,145904210⟩
def r11 : Affine := ⟨10,10,false,-17918858065,0,-352517608,278069121,350899635,141860017⟩
def r12 : Affine := ⟨10,10,false,4243959001,0,975726806,154793497,-399096180,170797754⟩
def r13 : Affine := ⟨10,10,false,-5900999601,0,233363920,253948743,0,152097989⟩
def r14 : Affine := ⟨10,10,false,-19438516561,0,415663540,179292675,360755293,122225478⟩
def r15 : Affine := ⟨10,10,false,-20344503388,0,424924790,173966224,379248198,130535376⟩
def r16 : Affine := ⟨10,10,false,-34972311191,0,610525810,98914216,737436325,77343390⟩
def r17 : Affine := ⟨10,10,false,-35060017560,0,723910620,270042637,680521669,161232966⟩
def r18 : Affine := ⟨10,10,false,-3334447347,-261510240,-3030811816,467117914,0,258422274⟩
def r19 : Affine := ⟨10,10,false,-16575608740,-2360157096,480924420,0,387715125,122517695⟩
def r20 : Affine := ⟨10,10,false,21379043445,-3069725208,0,125205996,-617961509,222096532⟩
def r21 : Affine := ⟨10,10,false,18159451954,-3260084880,564265200,0,-528277392,123064766⟩
def r22 : Affine := ⟨10,10,false,-29141568698,-4594511256,878823660,0,663112532,269119576⟩
def r23 : Affine := ⟨11,11,false,-10678244218,0,933343812,236365177,0,188113094⟩
def r24 : Affine := ⟨11,11,false,-15885292819,1073810552,533868464,24608716,0,176074753⟩
def r25 : Affine := ⟨11,11,false,-11776875941,0,605965744,483765174,0,314369614⟩
def r26 : Affine := ⟨11,11,false,-2118187366,-184505984,-1852885854,321569175,0,164703374⟩
def r27 : Affine := ⟨11,11,false,-1947055498,-2493743486,285219780,86891567,0,164703374⟩
def r28 : Affine := ⟨11,11,false,19942279857,-3833765650,590061856,0,-572803609,151504577⟩
def r29 : Affine := ⟨11,11,false,-19293925485,-2288859168,515915020,0,455407758,115723379⟩
def r30 : Affine := ⟨7,12,true,-2622613498,0,129652010,141795178,0,77970829⟩
def r31 : Affine := ⟨7,12,true,-1207306488,-1943458270,226092990,74040112,0,122780753⟩
def r32 : Affine := ⟨12,12,false,-8011321604,0,743669494,181541247,0,156211816⟩
def r33 : Affine := ⟨13,13,false,4541797676,734836152,729052584,133234485,-531012797,214484338⟩
def r34 : Affine := ⟨13,13,true,4290895989,0,175824512,116909545,-193390742,66679936⟩
def r35 : Affine := ⟨13,13,true,2926201059,0,271384656,78441864,-161936247,44940520⟩
def r36 : Affine := ⟨13,13,true,1923078892,0,307776296,52509903,-139727698,41456351⟩
def r37 : Affine := ⟨13,13,true,1655992744,0,309331256,47722937,-135889912,56411062⟩
def r38 : Affine := ⟨13,13,true,1279720114,332950280,0,0,-131104513,57809864⟩
def r39 : Affine := ⟨13,13,true,973930743,77153104,256983592,29280996,-119489982,47028839⟩
def r40 : Affine := ⟨13,13,true,436368920,200521256,154331264,22819941,-108946174,40661266⟩
def r41 : Affine := ⟨13,13,true,-17383118745,217420820,71742290,0,368238790,35838761⟩
def r42 : Affine := ⟨13,13,true,-2977334025,0,127082170,137084401,0,77058157⟩
def r43 : Affine := ⟨13,13,true,-7484545344,0,178056070,97835843,123431913,63666774⟩
def r44 : Affine := ⟨13,13,true,-8655180981,0,198964090,103578921,149937887,63693904⟩
def r45 : Affine := ⟨13,13,true,-14299192796,0,259854860,56739370,292218776,46384657⟩
def r46 : Affine := ⟨13,13,true,-6523147229,-159716154,-1531612090,274932654,109984600,130364607⟩
def r47 : Affine := ⟨13,13,true,-1784317857,-488455916,-1197151592,-103179853,0,118107598⟩
def r48 : Affine := ⟨13,13,true,11836127824,-1706641222,0,101371513,-352597871,120059668⟩
def r49 : Affine := ⟨13,13,true,-9526257457,-1934049858,319620210,20411926,203224556,105308257⟩
def r50 : Affine := ⟨13,13,true,13226760857,-2643790682,395862864,0,-394989557,109254661⟩
def r51 : Affine := ⟨13,13,true,-2292987739,-1765871760,442493942,0,0,59208807⟩
def r52 : Affine := ⟨13,13,true,-14218918246,-1854942576,396518340,20090737,314999978,99319697⟩

def rates : List Affine := [
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,
  r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,
  r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,
  r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,
  r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,
  r50,r51,r52]

theorem reduction0 : p0.ready ∧ reduce p0 = r0 := by decide +kernel
theorem reduction1 : p1.ready ∧ reduce p1 = r1 := by decide +kernel
theorem reduction2 : p2.ready ∧ reduce p2 = r2 := by decide +kernel
theorem reduction3 : p3.ready ∧ reduce p3 = r3 := by decide +kernel
theorem reduction4 : p4.ready ∧ reduce p4 = r4 := by decide +kernel
theorem reduction5 : p5.ready ∧ reduce p5 = r5 := by decide +kernel
theorem reduction6 : p6.ready ∧ reduce p6 = r6 := by decide +kernel
theorem reduction7 : p7.ready ∧ reduce p7 = r7 := by decide +kernel
theorem reduction8 : p8.ready ∧ reduce p8 = r8 := by decide +kernel
theorem reduction9 : p9.ready ∧ reduce p9 = r9 := by decide +kernel
theorem reduction10 : p10.ready ∧ reduce p10 = r10 := by decide +kernel
theorem reduction11 : p11.ready ∧ reduce p11 = r11 := by decide +kernel
theorem reduction12 : p12.ready ∧ reduce p12 = r12 := by decide +kernel
theorem reduction13 : p13.ready ∧ reduce p13 = r13 := by decide +kernel
theorem reduction14 : p14.ready ∧ reduce p14 = r14 := by decide +kernel
theorem reduction15 : p15.ready ∧ reduce p15 = r15 := by decide +kernel
theorem reduction16 : p16.ready ∧ reduce p16 = r16 := by decide +kernel
theorem reduction17 : p17.ready ∧ reduce p17 = r17 := by decide +kernel
theorem reduction18 : p18.ready ∧ reduce p18 = r18 := by decide +kernel
theorem reduction19 : p19.ready ∧ reduce p19 = r19 := by decide +kernel
theorem reduction20 : p20.ready ∧ reduce p20 = r20 := by decide +kernel
theorem reduction21 : p21.ready ∧ reduce p21 = r21 := by decide +kernel
theorem reduction22 : p22.ready ∧ reduce p22 = r22 := by decide +kernel
theorem reduction23 : p23.ready ∧ reduce p23 = r23 := by decide +kernel
theorem reduction24 : p24.ready ∧ reduce p24 = r24 := by decide +kernel
theorem reduction25 : p25.ready ∧ reduce p25 = r25 := by decide +kernel
theorem reduction26 : p26.ready ∧ reduce p26 = r26 := by decide +kernel
theorem reduction27 : p27.ready ∧ reduce p27 = r27 := by decide +kernel
theorem reduction28 : p28.ready ∧ reduce p28 = r28 := by decide +kernel
theorem reduction29 : p29.ready ∧ reduce p29 = r29 := by decide +kernel
theorem reduction30 : p30.ready ∧ reduce p30 = r30 := by decide +kernel
theorem reduction31 : p31.ready ∧ reduce p31 = r31 := by decide +kernel
theorem reduction32 : p32.ready ∧ reduce p32 = r32 := by decide +kernel
theorem reduction33 : p33.ready ∧ reduce p33 = r33 := by decide +kernel
theorem reduction34 : p34.ready ∧ reduce p34 = r34 := by decide +kernel
theorem reduction35 : p35.ready ∧ reduce p35 = r35 := by decide +kernel
theorem reduction36 : p36.ready ∧ reduce p36 = r36 := by decide +kernel
theorem reduction37 : p37.ready ∧ reduce p37 = r37 := by decide +kernel
theorem reduction38 : p38.ready ∧ reduce p38 = r38 := by decide +kernel
theorem reduction39 : p39.ready ∧ reduce p39 = r39 := by decide +kernel
theorem reduction40 : p40.ready ∧ reduce p40 = r40 := by decide +kernel
theorem reduction41 : p41.ready ∧ reduce p41 = r41 := by decide +kernel
theorem reduction42 : p42.ready ∧ reduce p42 = r42 := by decide +kernel
theorem reduction43 : p43.ready ∧ reduce p43 = r43 := by decide +kernel
theorem reduction44 : p44.ready ∧ reduce p44 = r44 := by decide +kernel
theorem reduction45 : p45.ready ∧ reduce p45 = r45 := by decide +kernel
theorem reduction46 : p46.ready ∧ reduce p46 = r46 := by decide +kernel
theorem reduction47 : p47.ready ∧ reduce p47 = r47 := by decide +kernel
theorem reduction48 : p48.ready ∧ reduce p48 = r48 := by decide +kernel
theorem reduction49 : p49.ready ∧ reduce p49 = r49 := by decide +kernel
theorem reduction50 : p50.ready ∧ reduce p50 = r50 := by decide +kernel
theorem reduction51 : p51.ready ∧ reduce p51 = r51 := by decide +kernel
theorem reduction52 : p52.ready ∧ reduce p52 = r52 := by decide +kernel

#print axioms reduction0
end Erdos151.Cap21.Limit.Maximum
