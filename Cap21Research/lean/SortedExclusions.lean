import SortedDecision
import SortedCertificate00
import SortedCertificate01
import SortedCertificate02
import SortedCertificate03
import SortedCertificate04
import SortedCertificate05
import SortedCertificate06
import SortedCertificate07
import SortedCertificate08
import SortedCertificate09
import SortedCertificate10
import SortedCertificate11
import SortedCertificate12
import SortedCertificate13
import SortedCertificate14
import SortedCertificate15
import SortedCertificate16
import SortedCertificate17
import SortedCertificate18
import SortedCertificate19
import SortedCertificate20
import SortedCertificate21
import SortedCertificate22
import SortedCertificate23
import SortedCertificate24
import SortedCertificate25
import SortedCertificate26
import SortedCertificate27
import SortedCertificate28
import SortedCertificate29
import SortedCertificate30
import SortedCertificate31
import SortedCertificate32
import SortedCertificate33
import SortedCertificate34
import SortedCertificate35
import SortedCertificate36
import SortedCertificate37
import SortedCertificate38
import SortedCertificate39

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

theorem allValid : ∀ r ∈ catalog, r.valid := by
  unfold catalog
  simp only [List.forall_mem_cons]
  exact ⟨
  valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8,valid9,valid10,valid11,
  valid12,valid13,valid14,valid15,valid16,valid17,valid18,valid19,valid20,valid21,valid22,valid23,
  valid24,valid25,valid26,valid27,valid28,valid29,valid30,valid31,valid32,valid33,valid34,valid35,
  valid36,valid37,valid38,valid39,valid40,valid41,valid42,valid43,valid44,valid45,valid46,valid47,
  valid48,valid49,valid50,valid51,valid52,valid53,valid54,valid55,valid56,valid57,valid58,valid59,
  valid60,valid61,valid62,valid63,valid64,valid65,valid66,valid67,valid68,valid69,valid70,valid71,
  valid72,valid73,valid74,valid75,valid76,valid77,valid78,valid79,valid80,valid81,valid82,valid83,
  valid84,valid85,valid86,valid87,valid88,valid89,valid90,valid91,valid92,valid93,valid94,valid95,
  valid96,valid97,valid98,valid99,valid100,valid101,valid102,valid103,valid104,valid105,valid106,valid107,
  valid108,valid109,valid110,valid111,valid112,valid113,valid114,valid115,valid116,valid117,valid118,valid119,
  valid120,valid121,valid122,valid123,valid124,valid125,valid126,valid127,valid128,valid129,valid130,valid131,
  valid132,valid133,valid134,valid135,valid136,valid137,valid138,valid139,valid140,valid141,valid142,valid143,
  valid144,valid145,valid146,valid147,valid148,valid149,valid150,valid151,valid152,valid153,valid154,valid155,
  valid156,valid157,valid158,valid159,valid160,valid161,valid162,valid163,valid164,valid165,valid166,valid167,
  valid168,valid169,valid170,valid171,valid172,valid173,valid174,valid175,valid176,valid177,valid178,valid179,
  valid180,valid181,valid182,valid183,valid184,valid185,valid186,valid187,valid188,valid189,valid190,valid191,
  valid192,valid193,valid194,valid195,valid196,valid197,valid198,valid199,valid200,valid201,valid202,valid203,
  valid204,valid205,valid206,valid207,valid208,valid209,valid210,valid211,valid212,valid213,valid214,valid215,
  valid216,valid217,valid218,valid219,valid220,valid221,valid222,valid223,valid224,valid225,valid226,valid227,
  valid228,valid229,valid230,valid231,valid232,valid233,valid234,valid235,valid236,valid237,valid238,valid239,
  valid240,valid241,valid242,valid243,valid244,valid245,valid246,valid247,valid248,valid249,valid250,valid251,
  valid252,valid253,valid254,valid255,valid256,valid257,valid258,valid259,valid260,valid261,valid262,valid263,
  valid264,valid265,valid266,valid267,valid268,valid269,valid270,valid271,valid272,valid273,valid274,valid275,
  valid276,valid277,valid278,valid279,valid280,valid281,valid282,valid283,valid284,valid285,valid286,valid287,
  valid288,valid289,valid290,valid291,valid292,valid293,valid294,valid295,valid296,valid297,valid298,valid299,
  valid300,valid301,valid302,valid303,valid304,valid305,valid306,valid307,valid308,valid309,valid310,valid311,
  valid312,valid313,valid314,valid315,valid316,valid317,valid318,valid319,valid320,valid321,valid322,valid323,
  valid324,valid325,valid326,valid327,valid328,valid329,valid330,valid331,valid332,valid333,valid334,valid335,
  valid336,valid337,valid338,valid339,valid340,valid341,valid342,valid343,valid344,valid345,valid346,valid347,
  valid348,valid349,valid350,valid351,valid352,valid353,valid354,valid355,valid356,valid357,valid358,valid359,
  valid360,valid361,valid362,valid363,valid364,valid365,valid366,valid367,valid368,valid369,valid370,valid371,
  valid372,valid373,valid374,valid375,valid376,valid377,valid378,valid379,valid380,valid381,valid382,valid383,
  valid384,valid385,valid386,valid387,valid388,valid389,valid390,valid391,valid392,valid393,valid394,valid395,
  valid396,valid397,valid398,valid399,valid400,valid401,valid402,valid403,valid404,valid405,valid406,valid407,
  valid408,valid409,valid410,valid411,valid412,valid413,valid414,valid415,valid416,valid417,valid418,valid419,
  valid420,valid421,valid422,valid423,valid424,valid425,valid426,valid427,valid428,valid429,valid430,valid431,
  valid432,valid433,valid434,valid435,valid436,valid437,valid438,valid439,valid440,valid441,valid442,valid443,
  valid444,valid445,valid446,valid447,valid448,valid449,valid450,valid451,valid452,valid453,valid454,valid455,
  valid456,valid457,valid458,valid459,valid460,valid461,valid462,valid463,valid464,valid465,valid466,valid467,
  valid468,valid469,valid470,valid471,valid472,valid473,valid474,valid475,valid476,valid477,valid478,valid479,
  valid480,valid481,valid482,valid483,valid484,valid485,by simp⟩

theorem impossible {v : Point} {h a X Z : ℕ} {D L U sharp}
    (bad : v ∈ blocked) (hx : v.bound ≤ X)
    (p : jointSorted v.pair v.flags h a X Z 177 D L U sharp) : False :=
  impossibleSingle allValid bad hx (forget p)

#print axioms allValid
#print axioms impossible
end Erdos151.Cap21.Limit.Sorted
