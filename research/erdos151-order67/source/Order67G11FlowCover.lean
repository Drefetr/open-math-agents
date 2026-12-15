import Order67G11FlowLevel1

/-! All initial states with energy at most 77.
Regenerate with python Order67G11FlowRender.py --write. -/
namespace Erdos151.Order67.G11Core.Flow
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def startl : Start := ⟨21,44,8,56,8,11,3,38⟩

private def triall : Guide :=
  (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,0⟩]))

private theorem proofl : startl.Covers :=
  Guide.covers (g := triall) Level1.valid (by decide +kernel)

private def startr : Start := ⟨21,44,8,56,12,220,3,38⟩

private def startrl : Start := ⟨21,44,8,56,12,15,3,38⟩

private def trialrl : Guide :=
  (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,0⟩]))

private theorem proofrl : startrl.Covers :=
  Guide.covers (g := trialrl) Level1.valid (by decide +kernel)

private def startrr : Start := ⟨21,44,8,56,16,220,3,38⟩

private def startrrl : Start := ⟨21,44,8,56,16,118,3,38⟩

private def startrrll : Start := ⟨21,44,8,56,16,67,3,38⟩

private def startrrlll : Start := ⟨21,44,8,32,16,67,3,38⟩

private def startrrllll : Start := ⟨21,44,8,32,16,41,3,32⟩

private def startrrlllll : Start := ⟨21,44,8,15,16,41,3,32⟩

private def trialrrlllll : Guide :=
  (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩]))

private theorem proofrrlllll : startrrlllll.Covers :=
  Guide.covers (g := trialrrlllll) Level1.valid (by decide +kernel)

private def startrrllllr : Start := ⟨21,44,16,32,16,41,3,32⟩

private def startrrllllrl : Start := ⟨21,21,16,32,16,41,4,32⟩

private def trialrrllllrl : Guide :=
  (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩]))

private theorem proofrrllllrl : startrrllllrl.Covers :=
  Guide.covers (g := trialrrllllrl) Level1.valid (by decide +kernel)

private def startrrllllrr : Start := ⟨22,44,16,32,16,41,4,32⟩

private def startrrllllrrl : Start := ⟨22,44,16,32,16,41,4,4⟩

private def trialrrllllrrl : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,0⟩]))

private theorem proofrrllllrrl : startrrllllrrl.Covers :=
  Guide.covers (g := trialrrllllrrl) Level1.valid (by decide +kernel)

private def startrrllllrrr : Start := ⟨22,44,16,32,16,41,5,32⟩

private def startrrllllrrrl : Start := ⟨22,44,16,24,16,41,5,32⟩

private def trialrrllllrrrl : Guide :=
  (.cut 2 28
 (.cut 0 33
 (.cut 3 14
 (.cut 1 20
 (.cut 2 22
 (.cut 0 31
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,0⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2306405959167115265⟩])))
 (.cut 0 31
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,0⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2306405959167115265⟩]))))
 (.cut 0 32
 (.pay (.pop 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,1407512322523139⟩])))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,5765170885304516609⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,5766859735164792839⟩])))))
 (.cut 2 19
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10378826816252018697⟩]))
 (.cut 1 21
 (.pay (.pop 31
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,5765170472987656193⟩])))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,11532030483030384650⟩]))
 (.cut 0 32
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2815436961914890⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,21,0⟩,⟨1,1,24,3096980658106379⟩])))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,5766860078762209287⟩])))))))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,66129275321170140332044⟩]))
 (.cut 0 42
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,85023354064773213913103⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,85026813673849403473939⟩])))))
 (.cut 1 17
 (.pay (.pop 41
 (.choose ⟨0,1,3,26,26⟩ [⟨1,1,18,0⟩,⟨0,0,36,11532029795835576330⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,47235194043742520606720⟩])))
 (.cut 1 21
 (.pay (.excess 14
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩])
 (.pop 33
 (.pop 31
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.excess 16
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,18,0⟩])
 (.pop 32
 (.excess 18
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,0⟩,⟨1,1,33,6192449487634432⟩,⟨0,0,36,2814749767106570⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,6192449487634445⟩,⟨0,0,36,2814749767106570⟩]))
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,25370747025814978573⟩,⟨0,0,36,11535688970532814858⟩]))))
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,113364469364156746694668⟩,⟨0,0,36,47235201080616938373132⟩]))))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,122811511833866654556186⟩]))
 (.cut 3 5
 (.pay (.excess 22
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,27676873159272824832⟩,⟨0,0,32,29983279255878893568⟩])
 (.pop 32
 (.choose ⟨0,1,2,26,21⟩ [⟨5,5,21,0⟩,⟨0,0,36,7601679797170203⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,33442606719652855808⟩,⟨0,0,36,31136482304181927936⟩]))))
 (.cut 3 6
 (.pay (.excess 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,29983279255879000064⟩])
 (.pop 29
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,0⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,141705590577263569641472⟩]))))
 (.cut 0 22
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,31⟩]))
 (.cut 0 33
 (.cut 2 34
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,35747886778913234970⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,35747886778913234970⟩,⟨0,0,36,38055700112963903520⟩])))
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,35747886778913234970⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,24,29983277469172498458⟩,⟨0,0,33,35745634979099549730⟩]))))
 (.cut 0 42
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,146414123128527595347983⟩]))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,85041801654096487251968⟩])))))))))))

private theorem proofrrllllrrrl : startrrllllrrrl.Covers :=
  Guide.covers (g := trialrrllllrrrl) Level1.valid (by decide +kernel)

private def startrrllllrrrr : Start := ⟨22,44,25,32,16,41,5,32⟩

private def startrrllllrrrrl : Start := ⟨22,22,25,32,25,41,5,32⟩

private def trialrrllllrrrrl : Guide :=
  (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,35⟩]))

private theorem proofrrllllrrrrl : startrrllllrrrrl.Covers :=
  Guide.covers (g := trialrrllllrrrrl) Level1.valid (by decide +kernel)

private def startrrllllrrrrr : Start := ⟨23,44,25,32,25,41,5,32⟩

private def startrrllllrrrrrl : Start := ⟨23,44,25,32,25,41,5,5⟩

private def trialrrllllrrrrrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,41515309738909237248⟩,⟨0,0,32,29983279255878893568⟩])
 (.pop 32
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,9853685769297950⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,33442606719652855808⟩,⟨0,0,36,34596091449091031040⟩]))))

private theorem proofrrllllrrrrrl : startrrllllrrrrrl.Covers :=
  Guide.covers (g := trialrrllllrrrrrl) Level1.valid (by decide +kernel)

private def startrrllllrrrrrr : Start := ⟨23,44,25,32,25,41,6,32⟩

private def startrrllllrrrrrrl : Start := ⟨23,44,25,32,25,41,6,19⟩

private def startrrllllrrrrrrll : Start := ⟨23,23,25,32,25,41,6,19⟩

private def trialrrllllrrrrrrll : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))

private theorem proofrrllllrrrrrrll : startrrllllrrrrrrll.Covers :=
  Guide.covers (g := trialrrllllrrrrrrll) Level1.valid (by decide +kernel)

private def startrrllllrrrrrrlr : Start := ⟨24,44,25,32,25,41,6,19⟩

private def startrrllllrrrrrrlrl : Start := ⟨24,34,25,32,25,41,6,19⟩

private def trialrrllllrrrrrrlrl : Guide :=
  (.cut 2 25
 (.pay (.excess 22
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,29983279255879000090⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,42658095670453338112⟩,⟨4,4,24,10378826816252018697⟩,⟨2,2,27,16144841714169806861⟩])))
 (.cut 2 33
 (.cut 3 6
 (.pay (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,1512231141376⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,44974918815535071232⟩])))
 (.cut 3 9
 (.pay (.pop 31
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,2405618061352⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,48434527960444174336⟩])))
 (.cut 1 25
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,29983279255879000090⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,29983279255879000090⟩,⟨0,0,36,50740932888383062059⟩])))
 (.cut 1 29
 (.cut 3 10
 (.pay (.pop 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,9853411327582253⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,54200261658581925888⟩])))
 (.cut 0 29
 (.cut 3 13
 (.pay (.pop 24
 (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,738377776⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,402751488⟩])))
 (.cut 2 32
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 25
 (.excess 26
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,180267⟩,⟨0,0,36,738377777⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,738377777⟩]))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,436383794⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,234881024⟩]))))
 (.cut 0 32
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,9854648278233139⟩]))
 (.cut 0 33
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,50740934468931104811⟩])
 (.excess 26
 (.choose ⟨0,3,4,25,25⟩ [⟨3,3,20,40359571010634121242⟩,⟨1,1,30,50740934125333721131⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,20,40359572797340516378⟩,⟨2,2,30,40364640583872098347⟩]))))
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,50742341843814625323⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨3,3,20,29983277469172498458⟩,⟨1,1,30,50740934056614211627⟩])))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,61118635385997668404⟩])))))))
 (.cut 0 32
 (.pay (.pop 31
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3642568699958⟩])
 (.excess 28
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,14921954259853363⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,9853410891268122⟩,⟨2,2,24,9853411327582264⟩]))))
 (.cut 3 16
 (.pay (.excess 30
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,61120324648174792761⟩])
 (.pop 33
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,61120324648359395386⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,61120324648174616576⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,61120324648174616576⟩]))))))))
 (.cut 3 8
 (.pay (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,2405617893376⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,68038978613683421184⟩,⟨0,0,32,70345385878336045056⟩])))
 (.cut 1 25
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,20757655419210571838⟩]))
 (.cut 0 31
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3642568699958⟩]))
 (.cut 3 14
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,72651791494375792640⟩])
 (.pop 33
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,72651792044131614720⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,72651791494375538688⟩]))))
 (.cut 0 32
 (.pay (.excess 30
 (.choose ⟨0,1,1,26,26⟩ [⟨1,1,21,9853411327582273⟩,⟨0,0,36,14921954377334850⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,14921954377334851⟩])))
 (.cut 1 31
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,61120325129529974784⟩]))
 (.pay (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,61120325128489787454⟩,⟨3,3,27,61120325129529974852⟩,⟨1,1,30,61120325129529974853⟩,⟨0,0,36,61120324648493674566⟩]))))))))))

private theorem proofrrllllrrrrrrlrl : startrrllllrrrrrrlrl.Covers :=
  Guide.covers (g := trialrrllllrrrrrrlrl) Level1.valid (by decide +kernel)

private def startrrllllrrrrrrlrr : Start := ⟨35,44,25,32,25,41,6,19⟩

private def trialrrllllrrrrrrlrr : Guide :=
  (.cut 2 25
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,340093409220156853428224⟩]))
 (.cut 1 25
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,122811521969439717195802⟩])
 (.pop 42
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,165303596943229669449743⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,85074095278174500814848⟩]))))
 (.cut 2 33
 (.cut 3 12
 (.cut 2 26
 (.pay (.pop 43
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,349540456475629767884800⟩])
 (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,349539300455425308098560⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨4,4,21,354207469492692563525632⟩,⟨3,3,27,358929835975562208739328⟩]))))
 (.cut 1 29
 (.cut 0 42
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,368434535219781825462272⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,368436835430061689643087⟩])))
 (.cut 0 43
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,392052133649577725132800⟩,⟨0,0,36,401499171895582434263040⟩]))
 (.pay (.excess 30
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,401493408409217663299663⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,297593269142072504352794⟩,⟨3,3,24,392050980442818134147091⟩]))))))
 (.cut 1 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,425116771451003363225686⟩]))
 (.cut 0 43
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,425116771732547059433563⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,425116766103254790942813⟩])))))
 (.cut 3 6
 (.pay (.pop 35
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,72649541962740793344⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,453457889566098735558750⟩])))
 (.cut 1 29
 (.cut 3 13
 (.cut 0 42
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,462904928937798233227264⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,462907226899508099129443⟩])))
 (.pay (.pop 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,477075487150920989515776⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,477076632191126248464483⟩]))))
 (.cut 1 31
 (.pay (.pop 41
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,116473507604164833280⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,477081254010242797568103⟩])))
 (.cut 3 7
 (.pay (.excess 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,510140125796289480753152⟩,⟨0,0,36,510140126359239434174464⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,21,477085853593730142961690⟩])))
 (.cut 3 13
 (.cut 0 42
 (.pay (.pop 41
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,116473507604164771840⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,477075478708251195867136⟩])))
 (.pay (.excess 30
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,477081255136418689613927⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,477088166754195397935123⟩,⟨3,4,23,477062802762569024368726⟩,⟨3,3,27,477081254010242361360487⟩]))))
 (.cut 0 43
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,477090477663754628690033⟩,⟨0,0,36,547928280751663946776667⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,547916741403382737473653⟩])))))))))))

private theorem proofrrllllrrrrrrlrr : startrrllllrrrrrrlrr.Covers :=
  Guide.covers (g := trialrrllllrrrrrrlrr) Level1.valid (by decide +kernel)

private theorem proofrrllllrrrrrrlr : startrrllllrrrrrrlr.Covers :=
  Guide.join 0 34 proofrrllllrrrrrrlrl proofrrllllrrrrrrlrr (by decide +kernel)

private theorem proofrrllllrrrrrrl : startrrllllrrrrrrl.Covers :=
  Guide.join 0 23 proofrrllllrrrrrrll proofrrllllrrrrrrlr (by decide +kernel)

private def startrrllllrrrrrrr : Start := ⟨23,44,25,32,25,41,20,32⟩

private def trialrrllllrrrrrrr : Guide :=
  (.cut 2 25
 (.pay (.pop 42
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,340093417386092273967222⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,340093409220156853321728⟩])))
 (.cut 0 33
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,40357320997526937718⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,20,16144841714169806862⟩,⟨2,2,23,40359572797340622874⟩,⟨1,1,33,40357320997526937718⟩])))
 (.cut 2 29
 (.pay (.pop 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9856573195452535⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,40385756363082919993⟩])))
 (.cut 2 31
 (.pay (.excess 26
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,20,40359571010634121242⟩,⟨1,1,26,83030619477818769526⟩,⟨0,0,36,139537565478621053048⟩])
 (.pop 32
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,34066788446929015⟩,⟨0,0,36,9859940449812600⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,40386037906795888760⟩]))))
 (.cut 3 26
 (.cut 2 33
 (.pay (.excess 26
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,20,40359571010634121242⟩,⟨1,1,26,83030619477818769526⟩,⟨0,0,36,139537565478621053048⟩])
 (.pop 31
 (.excess 30
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,8316264939639⟩,⟨0,0,36,8316264939640⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,2405181792282⟩,⟨4,4,24,4947802619976⟩,⟨2,2,27,8316264939639⟩]))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,141843974737128554618⟩]))))
 (.cut 0 28
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,436314231⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,20,106522⟩,⟨3,4,23,294984⟩,⟨1,1,27,436314231⟩])))
 (.cut 2 40
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,436314231⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,20,295030⟩,⟨2,2,23,436314231⟩,⟨1,1,33,436281468⟩])))
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,436281469⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,436314236⟩,⟨1,1,33,436281469⟩,⟨0,0,36,2131226750⟩])))))
 (.cut 0 32
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9860351995113600⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,9860351995113601⟩])))
 (.pay (.excess 30
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,146456787134485852278⟩,⟨2,2,30,146456787136566268009⟩,⟨0,0,33,40387445762699038825⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,40389134612559302786⟩]))))))
 (.cut 2 40
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,153376005012423405700⟩,⟨0,0,36,154529207992006963332⟩])
 (.pop 32
 (.choose ⟨0,3,4,25,25⟩ [⟨2,2,20,35756049852493943⟩,⟨1,1,33,37445312029618308⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,153376005013983740036⟩,⟨0,0,36,154529207993567297666⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,154529207992006963335⟩])))))))
 (.cut 2 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,656569236059678701031560⟩]))
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,27,599770552505789589749786⟩,⟨0,0,36,666016269238925691150476⟩])
 (.pop 42
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,599903144954255670468726⟩,⟨0,0,36,670739788926357833474188⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,670740937907141681397900⟩]))))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,684910354174774073204876⟩])
 (.pop 42
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,165450041342443502657676⟩,⟨0,0,36,694357393548327956996236⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,694358534929015290511500⟩]))))
 (.cut 0 43
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,717974991977505381507221⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,717973838493463674966169⟩]))))))))

private theorem proofrrllllrrrrrrr : startrrllllrrrrrrr.Covers :=
  Guide.covers (g := trialrrllllrrrrrrr) Level1.valid (by decide +kernel)

private theorem proofrrllllrrrrrr : startrrllllrrrrrr.Covers :=
  Guide.join 3 19 proofrrllllrrrrrrl proofrrllllrrrrrrr (by decide +kernel)

private theorem proofrrllllrrrrr : startrrllllrrrrr.Covers :=
  Guide.join 3 5 proofrrllllrrrrrl proofrrllllrrrrrr (by decide +kernel)

private theorem proofrrllllrrrr : startrrllllrrrr.Covers :=
  Guide.join 0 22 proofrrllllrrrrl proofrrllllrrrrr (by decide +kernel)

private theorem proofrrllllrrr : startrrllllrrr.Covers :=
  Guide.join 1 24 proofrrllllrrrl proofrrllllrrrr (by decide +kernel)

private theorem proofrrllllrr : startrrllllrr.Covers :=
  Guide.join 3 4 proofrrllllrrl proofrrllllrrr (by decide +kernel)

private theorem proofrrllllr : startrrllllr.Covers :=
  Guide.join 0 21 proofrrllllrl proofrrllllrr (by decide +kernel)

private theorem proofrrllll : startrrllll.Covers :=
  Guide.join 1 15 proofrrlllll proofrrllllr (by decide +kernel)

private def startrrlllr : Start := ⟨21,44,8,32,42,67,3,32⟩

private def startrrlllrl : Start := ⟨21,44,8,15,42,67,3,32⟩

private def trialrrlllrl : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))

private theorem proofrrlllrl : startrrlllrl.Covers :=
  Guide.covers (g := trialrrlllrl) Level1.valid (by decide +kernel)

private def startrrlllrr : Start := ⟨21,44,16,32,42,67,3,32⟩

private def startrrlllrrl : Start := ⟨21,44,16,17,42,67,4,32⟩

private def trialrrlllrrl : Guide :=
  (.pay (.pop 41
 (.choose ⟨0,1,4,27,27⟩ [⟨1,2,17,0⟩,⟨0,0,32,177593258855867875482⟩])
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,727421988273634817343488⟩])))

private theorem proofrrlllrrl : startrrlllrrl.Covers :=
  Guide.covers (g := trialrrlllrrl) Level1.valid (by decide +kernel)

private def startrrlllrrr : Start := ⟨21,44,18,32,42,67,4,32⟩

private def startrrlllrrrl : Start := ⟨21,44,18,21,42,67,4,32⟩

private def trialrrlllrrrl : Guide :=
  (.pay (.excess 14
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,29,736869070992479688327323⟩]))))

private theorem proofrrlllrrrl : startrrlllrrrl.Covers :=
  Guide.covers (g := trialrrlllrrrl) Level1.valid (by decide +kernel)

private def startrrlllrrrr : Start := ⟨21,44,22,32,42,67,4,32⟩

private def startrrlllrrrrl : Start := ⟨21,44,22,23,42,67,5,32⟩

private def trialrrlllrrrrl : Guide :=
  (.pay (.pop 21
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,4,1,37,37⟩ [⟨0,0,25,741592590689117875589277⟩])))

private theorem proofrrlllrrrrl : startrrlllrrrrl.Covers :=
  Guide.covers (g := trialrrlllrrrrl) Level1.valid (by decide +kernel)

private def startrrlllrrrrr : Start := ⟨21,44,24,32,42,67,5,32⟩

private def startrrlllrrrrrl : Start := ⟨21,22,24,32,42,67,5,32⟩

private def trialrrlllrrrrrl : Guide :=
  (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,31⟩]))

private theorem proofrrlllrrrrrl : startrrlllrrrrrl.Covers :=
  Guide.covers (g := trialrrlllrrrrrl) Level1.valid (by decide +kernel)

private def startrrlllrrrrrr : Start := ⟨23,44,24,32,42,67,5,32⟩

private def startrrlllrrrrrrl : Start := ⟨23,44,24,32,42,67,5,5⟩

private def trialrrlllrrrrrrl : Guide :=
  (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,162601630910240116854⟩]))

private theorem proofrrlllrrrrrrl : startrrlllrrrrrrl.Covers :=
  Guide.covers (g := trialrrlllrrrrrrl) Level1.valid (by decide +kernel)

private def startrrlllrrrrrrr : Start := ⟨23,44,24,32,42,67,6,32⟩

private def startrrlllrrrrrrrl : Start := ⟨23,44,24,32,42,67,6,19⟩

private def trialrrlllrrrrrrrl : Guide :=
  (.cut 0 23
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 2 54
 (.cut 0 31
 (.pay (.excess 26
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,20,2405181792282⟩,⟨0,0,29,10791592513678⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,29,9760800301157⟩])))
 (.cut 1 25
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,741592590689117874946205⟩])
 (.pop 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,670739795119904467308662⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,670738635724475395473408⟩]))))
 (.cut 0 32
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,39980238285426807⟩])
 (.choose ⟨0,1,3,26,23⟩ [⟨3,5,19,9862415777386561⟩,⟨2,2,23,39980238285426807⟩,⟨0,0,36,28438939606519914⟩])))
 (.cut 3 6
 (.pay (.pop 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,477075504324537858654208⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,538472018291123795525632⟩])))
 (.cut 1 29
 (.cut 2 49
 (.pay (.excess 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,666016269241605750902784⟩])
 (.pop 42
 (.pop 34
 (.pop 33
 (.choose ⟨0,1,3,26,23⟩ [⟨3,5,19,40396455021541064861⟩,⟨2,2,23,163754833889823674509⟩,⟨0,0,36,167214442831208370321⟩])
 (.excess 26
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,163754833889823674486⟩,⟨0,0,36,167214442831208370320⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨4,5,20,162606123720908996765⟩,⟨2,2,23,163754833889823674486⟩,⟨0,0,36,167214442831208370320⟩])))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,670739788927457613697024⟩]))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,684910354177454787645580⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,694355091646793705443487⟩])))
 (.cut 1 31
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,774657228205910074728609⟩]))
 (.cut 0 43
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,774657228490477427892386⟩])
 (.pop 41
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,116473509118191075328⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,774657228490477511778469⟩]))))
 (.pay (.choose ⟨0,4,3,29,29⟩ [⟨1,1,27,774657228208933815591073⟩,⟨0,0,36,774657229053358745735285⟩])))))))))
 (.cut 0 32
 (.pay (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,2132937801728⟩])
 (.excess 30
 (.choose ⟨0,1,4,26,26⟩ [⟨2,5,18,9862415777386663⟩,⟨1,1,21,39980238285426807⟩,⟨0,0,36,28438733448077480⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,19,39980238285426807⟩]))))
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,116473509118191075328⟩]))
 (.cut 1 31
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,547991693967900470321321⟩]))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,547991710860247363670188⟩])))))))

private theorem proofrrlllrrrrrrrl : startrrlllrrrrrrrl.Covers :=
  Guide.covers (g := trialrrlllrrrrrrrl) Level1.valid (by decide +kernel)

private def startrrlllrrrrrrrr : Start := ⟨23,44,24,32,42,67,20,32⟩

private def trialrrlllrrrrrrrr : Guide :=
  (.cut 2 54
 (.cut 1 25
 (.pay (.pop 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,670739795119904467308662⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,670738635724475395473408⟩])))
 (.cut 1 29
 (.pay (.excess 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,741592590689117875589120⟩])
 (.pop 32
 (.choose ⟨0,2,1,29,29⟩ [⟨0,0,27,39980238285426807⟩])
 (.pop 42
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,21,670739795119904467308662⟩,⟨0,0,33,684910354458929764376738⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,684910359244348049727649⟩])))))
 (.cut 0 32
 (.pay (.excess 30
 (.choose ⟨0,1,4,26,26⟩ [⟨1,1,18,39980238285426807⟩,⟨0,0,36,41386925974171824⟩])
 (.pop 25
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,18,2634666126⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨2,2,19,39980238285426807⟩,⟨1,1,33,9861591143616689⟩]))))
 (.cut 0 43
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,845510023495435212693666⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,633004675400024906670242⟩,⟨0,0,33,864404102238832127778997⟩])))
 (.pay (.choose ⟨0,4,3,29,29⟩ [⟨1,1,27,864402949038395567591593⟩,⟨0,0,36,864402949038395567591577⟩]))))))
 (.cut 1 29
 (.pay (.excess 24
 (.choose ⟨0,1,3,27,27⟩ [⟨1,3,18,670757093446073197383837⟩,⟨0,0,29,873851141892896281186488⟩])
 (.pop 33
 (.pop 32
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,39980238285426807⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,163754833892457054208⟩]))
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,888021700670827503780026⟩]))))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,897468740322145059066045⟩])
 (.pop 33
 (.pop 32
 (.choose ⟨0,4,3,33,33⟩ [⟨1,2,21,39980238285426807⟩,⟨0,0,32,8738784167059647⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,219108579180764979390⟩,⟨0,0,32,35794341491989278901⟩]))
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,911639299100417328926906⟩]))))
 (.cut 0 43
 (.pay (.excess 28
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,897468740324412801798333⟩])
 (.pop 28
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,21,2634666126⟩,⟨1,2,29,3188449474⟩,⟨0,0,32,3238793411⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,935255744608227048542404⟩,⟨0,0,32,944703937182905089642695⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,944703936902049292906697⟩]))))))

private theorem proofrrlllrrrrrrrr : startrrlllrrrrrrrr.Covers :=
  Guide.covers (g := trialrrlllrrrrrrrr) Level1.valid (by decide +kernel)

private theorem proofrrlllrrrrrrr : startrrlllrrrrrrr.Covers :=
  Guide.join 3 19 proofrrlllrrrrrrrl proofrrlllrrrrrrrr (by decide +kernel)

private theorem proofrrlllrrrrrr : startrrlllrrrrrr.Covers :=
  Guide.join 3 5 proofrrlllrrrrrrl proofrrlllrrrrrrr (by decide +kernel)

private theorem proofrrlllrrrrr : startrrlllrrrrr.Covers :=
  Guide.join 0 22 proofrrlllrrrrrl proofrrlllrrrrrr (by decide +kernel)

private theorem proofrrlllrrrr : startrrlllrrrr.Covers :=
  Guide.join 1 23 proofrrlllrrrrl proofrrlllrrrrr (by decide +kernel)

private theorem proofrrlllrrr : startrrlllrrr.Covers :=
  Guide.join 1 21 proofrrlllrrrl proofrrlllrrrr (by decide +kernel)

private theorem proofrrlllrr : startrrlllrr.Covers :=
  Guide.join 1 17 proofrrlllrrl proofrrlllrrr (by decide +kernel)

private theorem proofrrlllr : startrrlllr.Covers :=
  Guide.join 1 15 proofrrlllrl proofrrlllrr (by decide +kernel)

private theorem proofrrlll : startrrlll.Covers :=
  Guide.join 2 41 proofrrllll proofrrlllr (by decide +kernel)

private def startrrllr : Start := ⟨21,44,33,56,16,67,3,38⟩

private def startrrllrl : Start := ⟨21,22,33,56,33,67,7,38⟩

private def trialrrllrl : Guide :=
  (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,202⟩]))

private theorem proofrrllrl : startrrllrl.Covers :=
  Guide.covers (g := trialrrllrl) Level1.valid (by decide +kernel)

private def startrrllrr : Start := ⟨23,44,33,56,33,67,7,38⟩

private def startrrllrrl : Start := ⟨23,44,33,43,33,67,7,38⟩

private def startrrllrrll : Start := ⟨23,44,33,43,33,50,7,38⟩

private def startrrllrrlll : Start := ⟨23,44,33,43,33,50,7,22⟩

private def startrrllrrllll : Start := ⟨23,23,33,43,33,50,7,22⟩

private def trialrrllrrllll : Guide :=
  (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,143360⟩]))

private theorem proofrrllrrllll : startrrllrrllll.Covers :=
  Guide.covers (g := trialrrllrrllll) Level1.valid (by decide +kernel)

private def startrrllrrlllr : Start := ⟨24,44,33,43,33,50,7,22⟩

private def startrrllrrlllrl : Start := ⟨24,34,33,43,33,50,7,22⟩

private def startrrllrrlllrll : Start := ⟨24,34,33,43,33,50,7,7⟩

private def trialrrllrrlllrll : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,4,20,235253421788505309184⟩,⟨0,0,24,237559827885144932352⟩]))

private theorem proofrrllrrlllrll : startrrllrrlllrll.Covers :=
  Guide.covers (g := trialrrllrrlllrll) Level1.valid (by decide +kernel)

private def startrrllrrlllrlr : Start := ⟨24,34,33,43,33,50,8,22⟩

private def startrrllrrlllrlrl : Start := ⟨24,34,33,38,33,50,8,22⟩

private def startrrllrrlllrlrll : Start := ⟨24,34,33,38,33,50,8,9⟩

private def trialrrllrrlllrlrll : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,28,26⟩ [⟨0,0,28,163754833889823674486⟩])
 (.pop 31
 (.pop 25
 (.excess 34
 (.choose ⟨0,1,5,25,17⟩ [⟨3,5,19,2634666191⟩,⟨3,3,23,2634666192⟩])
 (.pop 24
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,3389411391⟩])
 (.excess 36
 (.choose ⟨0,1,3,25,19⟩ [⟨4,4,20,2634870991⟩])
 (.choose ⟨0,1,3,25,18⟩ [⟨5,5,21,2634870991⟩,⟨4,4,24,2634875089⟩]))))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,3,24,13884875153408⟩,⟨0,0,28,13883717079040⟩]))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,72651794656427769856⟩]))))

private theorem proofrrllrrlllrlrll : startrrllrrlllrlrll.Covers :=
  Guide.covers (g := trialrrllrrlllrlrll) Level1.valid (by decide +kernel)

private def startrrllrrlllrlrlr : Start := ⟨24,34,33,38,33,50,10,22⟩

private def startrrllrrlllrlrlrl : Start := ⟨24,34,33,38,33,41,10,22⟩

private def trialrrllrrlllrlrlrl : Guide :=
  (.cut 3 12
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,163754833889823674486⟩])
 (.pop 32
 (.excess 30
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,56868736888066167⟩,⟨0,0,36,56867706095853780⟩])
 (.pop 29
 (.pop 26
 (.pop 24
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,3389411391⟩])
 (.excess 36
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,2634666197⟩,⟨3,4,23,2634342614⟩,⟨3,3,27,2634604645⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,2634666197⟩,⟨4,4,24,2634600662⟩,⟨3,3,27,2634604645⟩])))
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,2634907863⟩,⟨3,3,23,2634907865⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,56864888345481216⟩])))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,72651794656427769856⟩]))))
 (.cut 3 14
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,163754833889823674486⟩])
 (.pop 31
 (.excess 32
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,13883968905317⟩])
 (.pop 27
 (.excess 34
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,21,643144⟩,⟨1,1,24,2634604645⟩])
 (.pop 24
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,3389669439⟩])
 (.excess 36
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,20,2634666202⟩,⟨3,3,24,2634604645⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,2634666202⟩,⟨3,3,24,2634604645⟩]))))
 (.choose ⟨0,1,3,25,21⟩ [⟨3,4,20,13883969224923⟩,⟨3,3,27,13883969224805⟩])))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,72651794656427769856⟩]))))
 (.cut 0 29
 (.cut 1 33
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2634666126⟩])
 (.pop 25
 (.excess 30
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,20,643229⟩,⟨1,1,23,2634666126⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,643144⟩,⟨2,2,23,2634666126⟩]))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,2634022912⟩]))))
 (.cut 2 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2634604765⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,21,2634666126⟩,⟨2,2,30,2634604683⟩])))
 (.cut 3 18
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,2634022912⟩])
 (.excess 36
 (.choose ⟨0,2,3,25,24⟩ [⟨2,2,20,2634604645⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,20,2634604645⟩]))))
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2634617054⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,20,2634666126⟩,⟨2,2,30,2634617055⟩])))
 (.cut 3 21
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,2382946304⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3389214720⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,2382364672⟩]))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3188449504⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,3188449504⟩,⟨0,0,36,3305918689⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3356262625⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,21,2634617055⟩,⟨2,2,27,3188449504⟩])))))))))
 (.cut 3 17
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,189125299924449771683⟩])
 (.pop 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,56864888345481216⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,72651794656427769856⟩]))))
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930294948164009984⟩]))
 (.cut 0 33
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,232932943661437427863⟩])
 (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,13885125951488⟩])
 (.excess 36
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,232927874156919025893⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,232953772809714016378⟩,⟨4,4,24,232929284486740189323⟩,⟨3,3,27,232927595636879925478⟩,⟨2,2,30,232927877111856636135⟩])))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,154554547546495017192⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,141872973945772822666⟩,⟨3,3,24,153401344566911459490⟩,⟨2,2,30,154534281348171853973⟩])))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,228344338522380853481⟩])))))))))

private theorem proofrrllrrlllrlrlrl : startrrllrrlllrlrlrl.Covers :=
  Guide.covers (g := trialrrllrrlllrlrlrl) Level1.valid (by decide +kernel)

private def startrrllrrlllrlrlrr : Start := ⟨24,34,33,38,42,50,10,22⟩

private def trialrrllrrlllrlrlrr : Guide :=
  (.cut 3 15
 (.pay (.excess 26
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,262930294944373002358⟩,⟨0,0,32,262930294948164681891⟩])
 (.pop 32
 (.excess 32
 (.choose ⟨0,2,1,29,28⟩ [⟨2,2,30,64191966523302114⟩,⟨0,0,32,64191966523302052⟩])
 (.pop 29
 (.excess 36
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,20,3792576613⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,20,3792576613⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,64191966522789888⟩])))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,262930294948164009984⟩]))))
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930294948164009984⟩]))
 (.cut 1 33
 (.pay (.excess 30
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,260623888920278061200⟩,⟨0,0,32,169520853533177123051⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,260623888916486410358⟩,⟨3,3,27,260623888920278061200⟩,⟨1,1,30,169520853533177123051⟩,⟨0,0,36,211036160798185218284⟩])))
 (.cut 0 29
 (.cut 3 21
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3792576512⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3791867904⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3791650816⟩]))))
 (.cut 1 35
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3792576512⟩]))
 (.cut 2 48
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3792576512⟩])
 (.pop 25
 (.pop 24
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,3792576749⟩,⟨2,2,30,3792576750⟩,⟨1,1,33,3792470241⟩,⟨0,0,36,3792470255⟩])
 (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3792617712⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,20,3792576735⟩,⟨3,3,27,3792621809⟩,⟨2,2,30,3792625906⟩,⟨1,1,33,3792617712⟩])))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3791650816⟩]))))
 (.pay (.excess 36
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,3792576737⟩,⟨0,0,32,3792470259⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,3792576748⟩,⟨2,2,30,3792576737⟩,⟨1,1,33,3792470259⟩,⟨0,0,36,3792470260⟩]))))))
 (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,232945889517501333749⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,232927877111856677110⟩,⟨1,1,33,232945889517501333749⟩,⟨0,0,36,232945889723659763959⟩])))
 (.cut 2 49
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,228348561403113595128⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,288293160605912555682⟩,⟨3,4,23,288273176501192405141⟩,⟨3,3,27,288297102286546493676⟩,⟨2,2,30,288297383830242681083⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,228347154577985859836⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,228347154577985859836⟩,⟨0,0,36,228347154577985859837⟩])))))))))

private theorem proofrrllrrlllrlrlrr : startrrllrrlllrlrlrr.Covers :=
  Guide.covers (g := trialrrllrrlllrlrlrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlllrlrlr : startrrllrrlllrlrlr.Covers :=
  Guide.join 2 41 proofrrllrrlllrlrlrl proofrrllrrlllrlrlrr (by decide +kernel)

private theorem proofrrllrrlllrlrl : startrrllrrlllrlrl.Covers :=
  Guide.join 3 9 proofrrllrrlllrlrll proofrrllrrlllrlrlr (by decide +kernel)

private def startrrllrrlllrlrr : Start := ⟨24,34,39,43,33,50,8,22⟩

private def trialrrllrrlllrlrr : Guide :=
  (.cut 3 15
 (.cut 1 39
 (.pay (.excess 30
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,29,262930294948164681891⟩])
 (.pop 32
 (.excess 34
 (.choose ⟨0,1,3,25,22⟩ [⟨3,3,19,64191966523302114⟩,⟨2,2,30,64191966523302100⟩])
 (.pop 31
 (.choose ⟨0,1,4,25,19⟩ [⟨3,3,19,15671833272421⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,64191966522789888⟩])))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,262930294948164009984⟩]))))
 (.cut 0 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩]))
 (.cut 3 10
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,288294569903900327936⟩,⟨0,0,32,262930296872477130752⟩]))
 (.cut 2 41
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,288294567843524993024⟩]))
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,262930294948315947008⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,262933392341307715840⟩])))))))
 (.cut 2 44
 (.cut 0 29
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,4311744512⟩]))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3792470241⟩])
 (.pop 25
 (.pop 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,4195328258⟩])
 (.excess 38
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,4195279088⟩,⟨0,0,36,4195361027⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,4195266795⟩,⟨4,4,24,4195266712⟩,⟨3,3,27,4195274976⟩,⟨2,2,30,4195279088⟩])))
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,4362076160⟩,⟨0,0,20,4378853376⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,4379672820⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,4379779308⟩,⟨3,3,24,4379660513⟩,⟨2,2,30,4379672838⟩])))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,2,3,27,27⟩ [⟨3,4,19,153411761477511614727⟩,⟨2,3,26,288273178287747805448⟩,⟨1,2,29,306752010508802375945⟩,⟨1,1,33,306752010508802375947⟩,⟨0,0,36,310211619447553048844⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,20,153411761477511614727⟩,⟨3,3,27,288273178287747805448⟩,⟨2,2,30,288305266435092824329⟩])))
 (.cut 1 41
 (.cut 0 33
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,288300758643577372942⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,288300763384785207567⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,310211619447720960268⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,288273178287898919176⟩,⟨3,3,24,288305266435260715273⟩,⟨2,2,30,288303014635447050508⟩]))))
 (.cut 0 33
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,288300763384785207567⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,288300763384785215761⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,288303014704166531347⟩,⟨0,0,36,288303014704166539517⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,288303014704166539540⟩])))))))
 (.cut 0 29
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,4311744512⟩]))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,29,3792470293⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,4379779224⟩,⟨3,4,23,4379779296⟩,⟨2,2,27,4379660513⟩])))
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,4379672820⟩,⟨0,1,32,3356586262⟩,⟨0,0,36,3356586264⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,4379779296⟩,⟨3,3,24,4379672853⟩,⟨2,2,30,4379672820⟩])))))
 (.cut 0 33
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,232945894465303658766⟩])
 (.excess 40
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,232945889723659763982⟩,⟨0,0,36,232945894464867598607⟩])
 (.pop 32
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,21,70386683753705736⟩,⟨4,4,24,74890626978459929⟩,⟨1,1,27,56871555058217242⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,288300762835616559388⟩,⟨3,3,24,288300762835616633117⟩,⟨2,2,30,288300763935145042190⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,310213872347046277372⟩])
 (.excess 38
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,310213872347046277372⟩,⟨0,0,36,228347156983167652093⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,228345749608284098813⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,228345749608284098813⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,228345749677003575572⟩]))))))))

private theorem proofrrllrrlllrlrr : startrrllrrlllrlrr.Covers :=
  Guide.covers (g := trialrrllrrlllrlrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlllrlr : startrrllrrlllrlr.Covers :=
  Guide.join 1 38 proofrrllrrlllrlrl proofrrllrrlllrlrr (by decide +kernel)

private theorem proofrrllrrlllrl : startrrllrrlllrl.Covers :=
  Guide.join 3 7 proofrrllrrlllrll proofrrllrrlllrlr (by decide +kernel)

private def startrrllrrlllrr : Start := ⟨35,44,33,43,33,50,7,22⟩

private def startrrllrrlllrrl : Start := ⟨35,44,33,37,33,50,7,22⟩

private def startrrllrrlllrrll : Start := ⟨35,44,33,37,33,41,7,22⟩

private def trialrrllrrlllrrll : Guide :=
  (.cut 3 14
 (.cut 0 39
 (.cut 1 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,116473516471175086080⟩]))
 (.cut 2 35
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,116473516471175086080⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,260623888916486410358⟩,⟨3,3,24,116508700843264561438⟩])))
 (.cut 3 7
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,189138252033867907072⟩])
 (.choose ⟨0,1,3,25,17⟩ [⟨5,5,21,260623888916486410358⟩])))
 (.cut 3 12
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,116473516471175086080⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,260623888916486410526⟩,⟨4,4,24,116508700844422189142⟩,⟨3,3,27,116508700843264561289⟩,⟨2,2,30,189141911208565809314⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,116508700844422189342⟩,⟨4,4,24,116508700843264561238⟩,⟨3,3,27,116504760193590530185⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,189125304803868254357⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,116508700843264561438⟩,⟨3,3,23,116504760193590530185⟩])))))))
 (.cut 2 39
 (.pay (.excess 30
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,1232726805477774246781114⟩])
 (.excess 32
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,21,1355650113246981684986013⟩,⟨3,3,24,1213751974094975321886806⟩,⟨1,1,30,1213837339260284834554017⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,21,1077030527923158501675296⟩,⟨2,2,27,1077035139887974480121992⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,1077030527923158501675296⟩,⟨3,3,24,1076803346089078184833110⟩])))))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,1213837339553717369413632⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,1077030527923161135698208⟩,⟨3,3,23,1077035139887974480121992⟩])))))
 (.cut 0 39
 (.cut 1 33
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,337869629727779201186⟩,⟨0,0,33,175286869048865464469⟩]))
 (.cut 3 16
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,189125304803868254357⟩])
 (.pop 35
 (.excess 34
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,296373183417672126550⟩,⟨2,2,24,296373183416514339110⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,296373183416514498646⟩,⟨3,3,23,335582087061066358921⟩]))
 (.choose ⟨0,1,5,25,17⟩ [⟨3,5,19,116473516471175569703⟩,⟨3,3,23,335582087058817585289⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,175307135247272628373⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,21,260623888916486410377⟩,⟨3,3,24,341328394241599742114⟩,⟨1,1,30,175286869048865562773⟩])))
 (.cut 3 20
 (.pay (.excess 34
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,211051079658524930247⟩,⟨0,0,36,343648593162357469481⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,21,344786314330490151074⟩,⟨2,2,30,345942895697526026439⟩])))
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,347095817202132873415⟩,⟨1,1,33,347107357676178010409⟩,⟨0,0,36,349413200685391704366⟩]))))))
 (.cut 3 17
 (.pay (.excess 32
 (.choose ⟨0,1,4,25,25⟩ [⟨2,4,18,1412091366375503054884950⟩,⟨1,1,25,1412176731540809933529249⟩])
 (.excess 34
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,1076859853037755205013792⟩,⟨2,2,24,1076888711257065123356833⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,5,19,1076803359881352043655456⟩,⟨3,3,23,1077035139887974564110497⟩]))))
 (.cut 2 35
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,1440673493501644175601968⟩]))
 (.cut 2 39
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,1450120532591867656433970⟩]))
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,1454840593231728087953714⟩,⟨0,0,36,1454842899074737301647669⟩])))))))

private theorem proofrrllrrlllrrll : startrrllrrlllrrll.Covers :=
  Guide.covers (g := trialrrllrrlllrrll) Level1.valid (by decide +kernel)

private def startrrllrrlllrrlr : Start := ⟨35,44,33,37,42,50,7,22⟩

private def trialrrllrrlllrrlr : Guide :=
  (.cut 3 7
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,1412176723664046440284321⟩])
 (.pop 42
 (.choose ⟨0,1,4,25,14⟩ [⟨5,5,21,1076960181978453951238262⟩,⟨4,4,24,1076824137240915359682870⟩])
 (.choose ⟨0,1,1,26,23⟩ [⟨0,0,36,1077060510359094163173687⟩]))))
 (.cut 3 15
 (.cut 0 39
 (.cut 1 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,344751974383330787328⟩]))
 (.cut 2 43
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,344769707925792596117⟩])
 (.excess 34
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,344787158757802627158⟩,⟨4,4,24,344805459098054807689⟩,⟨2,2,27,344786314330490151074⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,344787158755420262486⟩,⟨3,4,23,344805459095672361097⟩,⟨3,3,27,344786314330490151074⟩]))))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨0,1,2,26,25⟩ [⟨3,5,19,344787158755420262714⟩,⟨2,2,23,344783218105746333858⟩,⟨1,1,33,344789974192919179463⟩,⟨0,0,36,347118335200269726011⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,366718000778586124605⟩])))
 (.cut 1 35
 (.cut 3 10
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,344769707925876494655⟩,⟨0,0,36,366718000778586124487⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,366718000778586124608⟩])))
 (.cut 2 46
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,344789974192919179583⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,344805459098054807689⟩,⟨2,2,23,344783218105746333858⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,344789974192919179463⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,20,344783218105746333858⟩])))))
 (.cut 2 47
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,344789974192919179583⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,344787158755420262721⟩,⟨3,3,23,344783218105746333858⟩,⟨2,2,30,345939517929085980991⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,347095817202132873415⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,20,344783218105746333858⟩,⟨2,2,30,371307168798876660031⟩]))))))))
 (.cut 2 43
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,1416899098317112365314371⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,5,19,1076803359881352043655254⟩,⟨3,3,23,1076888711257065123356833⟩])))
 (.cut 2 46
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,1,32,1416899098317112365314371⟩,⟨0,0,36,1520832666958835336638788⟩])
 (.pop 42
 (.choose ⟨0,1,5,25,17⟩ [⟨3,5,19,1076816094936778888667461⟩,⟨3,3,23,1076888711267029447483554⟩])
 (.excess 34
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,1077035139890651906461832⟩,⟨2,2,23,1076888711260088780333217⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,1077035139890654539796616⟩,⟨3,3,23,1076888711260088780333217⟩])))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,1412176749567166084284416⟩,⟨0,0,32,1520791153058945211301888⟩])
 (.pop 43
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,1454842910056934317781320⟩])
 (.excess 34
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,20,1076888711260088780333217⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,3,19,1076888711260088780333217⟩]))))))))
 (.cut 0 39
 (.cut 1 33
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,211051079658524930247⟩]))
 (.cut 2 46
 (.cut 3 20
 (.pay (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,21,344816150678021480610⟩,⟨1,1,33,347121994374966964543⟩,⟨0,0,36,351726929735597191465⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,20,344816150678021480610⟩,⟨2,2,30,345969072870360117567⟩])))
 (.pay (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,341330928137197551937⟩,⟨4,4,24,175310231472016445759⟩,⟨2,2,27,380530540835731435839⟩,⟨1,1,33,380550530438160740649⟩,⟨0,0,36,354033335832203260206⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,351726929735597191367⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,351726929735597191465⟩,⟨0,0,36,354033335832203260206⟩])))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,1440673493508035086938443⟩,⟨0,0,36,1454842898799653236273461⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,1454842917089135811129653⟩]))))))

private theorem proofrrllrrlllrrlr : startrrllrrlllrrlr.Covers :=
  Guide.covers (g := trialrrllrrlllrrlr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlllrrl : startrrllrrlllrrl.Covers :=
  Guide.join 2 41 proofrrllrrlllrrll proofrrllrrlllrrlr (by decide +kernel)

private def startrrllrrlllrrr : Start := ⟨35,44,38,42,33,50,7,22⟩

private def startrrllrrlllrrrl : Start := ⟨35,39,38,42,38,50,8,15⟩

private def startrrllrrlllrrrll : Start := ⟨35,39,38,42,38,44,8,15⟩

private def trialrrllrrlllrrrll : Guide :=
  (.cut 3 8
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,387475942622990696448⟩,⟨0,0,32,389782348582157811712⟩]))
 (.cut 1 40
 (.cut 2 41
 (.cut 3 9
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,395548363961230766080⟩]))
 (.cut 3 12
 (.cut 2 39
 (.pay (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,380527444613520978264⟩])
 (.pop 35
 (.choose ⟨0,2,3,25,23⟩ [⟨4,4,21,262958730931290120513⟩,⟨3,3,27,262958730931290120341⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,399007965684436299776⟩,⟨0,0,36,400160891930687143936⟩]))))
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,402467574554466189312⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,407080391283165229406⟩]))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,345939517931619340288⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,407080391420603560290⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,407080676056676200802⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,407080676056676843875⟩]))))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,412846401370718982144⟩,⟨0,0,32,380527444613520977920⟩])
 (.pop 35
 (.excess 36
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,20,344816157756245438626⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,4,20,262958730931290120513⟩,⟨3,3,27,262958730930350604437⟩]))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,407080391283165098343⟩]))))
 (.cut 3 11
 (.pay (.excess 38
 (.choose ⟨0,5,4,30,30⟩ [⟨3,3,24,415144369537598333077⟩,⟨2,2,30,402470397756730327384⟩,⟨0,0,33,407080676056676823401⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,407080676056676823402⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,407080676056676200802⟩,⟨0,0,36,407080676056676843875⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,407080676056676843875⟩]))))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,407080676056676200802⟩,⟨0,0,36,407080676056676843875⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,407080676056676843875⟩])))
 (.cut 3 14
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,262968301150039683072⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,262968302730034332012⟩])))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,262969147154964463981⟩,⟨0,0,36,262969147154964463983⟩]))))))

private theorem proofrrllrrlllrrrll : startrrllrrlllrrrll.Covers :=
  Guide.covers (g := trialrrllrrlllrrrll) Level1.valid (by decide +kernel)

private def startrrllrrlllrrrlr : Start := ⟨35,39,38,42,45,50,8,15⟩

private def trialrrllrrlllrrrlr : Guide :=
  (.cut 3 8
 (.pay (.choose ⟨0,1,0,27,25⟩ [⟨0,1,32,427838047389570503024⟩,⟨0,0,36,427838047389570503028⟩]))
 (.cut 1 40
 (.cut 3 9
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,25⟩ [⟨0,1,32,366718007996664541557⟩,⟨0,0,36,407080393757066391926⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,407080393757066391927⟩])))
 (.cut 2 47
 (.cut 3 10
 (.pay (.excess 12
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,0⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,433591107151677063489⟩,⟨4,4,24,434744028656283918485⟩,⟨3,3,27,402467574623187054970⟩,⟨2,2,30,438199134066743996795⟩,⟨0,0,33,438209271907550097789⟩])))
 (.cut 0 37
 (.cut 1 39
 (.cut 3 14
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,441676482319939354624⟩])
 (.pop 35
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,20,262958730929159303489⟩,⟨3,3,23,262958730930350489749⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,407080676056676692352⟩]))))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,445136091258689449984⟩])))
 (.cut 3 14
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,445136092907956892035⟩,⟨0,0,36,445136092907957535108⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,445136092907957535109⟩])))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,445136092907957535075⟩,⟨0,0,36,445136092907957535110⟩]))))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,407080391420604051847⟩]))))
 (.cut 3 14
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,453208505724863016960⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,407080391420604363146⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,407080391420603560332⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,407080391420604375437⟩]))))))
 (.cut 3 9
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,445136377131713294711⟩])
 (.choose ⟨0,1,3,25,17⟩ [⟨5,5,21,434757549214187798677⟩])))
 (.cut 2 47
 (.cut 3 10
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,445136377131713294717⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,21,434757549214187798677⟩])))
 (.cut 3 13
 (.cut 0 35
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,262968305478780121088⟩,⟨0,0,32,262978720052951695360⟩]))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,445136377131713479050⟩])))
 (.cut 0 35
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,262979001045699526656⟩]))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,445136376581957665170⟩])))))
 (.cut 0 35
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,445140598775327637900⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,262979001046892069231⟩])))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,445136376581957665170⟩])))))))

private theorem proofrrllrrlllrrrlr : startrrllrrlllrrrlr.Covers :=
  Guide.covers (g := trialrrllrrlllrrrlr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlllrrrl : startrrllrrlllrrrl.Covers :=
  Guide.join 2 44 proofrrllrrlllrrrll proofrrllrrlllrrrlr (by decide +kernel)

private def startrrllrrlllrrrr : Start := ⟨35,39,38,42,38,50,16,22⟩

private def trialrrllrrlllrrrr : Guide :=
  (.cut 2 39
 (.pay (.excess 36
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,380549967353301725481⟩,⟨0,0,36,354033335834736619822⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,465854055407648797075⟩])))
 (.cut 2 45
 (.cut 1 40
 (.cut 3 19
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,344816151296949846178⟩,⟨2,2,30,380556718011098886463⟩,⟨1,1,33,380550530440694100265⟩,⟨0,0,36,354033335834736619822⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,468154831867281699221⟩])))
 (.cut 2 40
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,468200437616737665429⟩,⟨0,0,36,468200437616737665431⟩]))
 (.cut 2 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,468200437616737665429⟩])
 (.pop 35
 (.choose ⟨1,0,0,25,25⟩ [⟨0,3,24,262980967523991719936⟩,⟨0,0,28,262981248998968442880⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,468200437616737866138⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,468200437616737665429⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,345969079263805391188⟩,⟨4,4,24,473943647818861592895⟩,⟨3,3,27,473943647818861592873⟩,⟨2,2,30,465894031520131531155⟩]))))))
 (.cut 1 39
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,465854055407648797084⟩,⟨0,0,36,477387774053344637341⟩]))
 (.pay (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,478555333837288980799⟩,⟨3,3,27,478555333837288980777⟩,⟨1,1,30,465894031520131596700⟩,⟨0,0,36,480847108870103253408⟩]))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,465894031520131596700⟩,⟨0,0,36,477426062003161940381⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,482004525865439150420⟩,⟨4,4,24,478579259210309386559⟩,⟨3,3,27,478579259210309386537⟩,⟨2,2,30,465897127744875348371⟩])))
 (.cut 2 42
 (.pay (.excess 40
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,465894032276045840796⟩,⟨0,0,36,480885671148071043488⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,478580109476395041087⟩,⟨4,4,24,484344716999429276067⟩,⟨3,3,27,484343872574499144101⟩,⟨2,2,30,484340776349755392412⟩])))
 (.cut 3 16
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,262984914014821199872⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,262984914151706771879⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,482038873990215582036⟩,⟨3,3,24,484344716999429275945⟩,⟨1,1,30,484340776349755392412⟩,⟨0,0,36,480885671148071043488⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,478580109476395041087⟩,⟨4,4,24,484344716999429275945⟩,⟨2,2,27,484340776349755294099⟩])))))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,354033335834736619822⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,477378203904136475037⟩])))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,490060340454812434856⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,480847108870103253408⟩])))
 (.pay (.excess 40
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,20,478580109476395041087⟩,⟨3,4,23,484344716999429275945⟩,⟨2,3,26,484343872574499143982⟩,⟨1,2,29,490111295534495318440⟩,⟨0,0,33,480885671697826857376⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,493570622997715534250⟩])))))))

private theorem proofrrllrrlllrrrr : startrrllrrlllrrrr.Covers :=
  Guide.covers (g := trialrrllrrlllrrrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlllrrr : startrrllrrlllrrr.Covers :=
  Guide.join 3 15 proofrrllrrlllrrrl proofrrllrrlllrrrr (by decide +kernel)

private theorem proofrrllrrlllrr : startrrllrrlllrr.Covers :=
  Guide.join 1 37 proofrrllrrlllrrl proofrrllrrlllrrr (by decide +kernel)

private theorem proofrrllrrlllr : startrrllrrlllr.Covers :=
  Guide.join 0 34 proofrrllrrlllrl proofrrllrrlllrr (by decide +kernel)

private theorem proofrrllrrlll : startrrllrrlll.Covers :=
  Guide.join 0 23 proofrrllrrllll proofrrllrrlllr (by decide +kernel)

private def startrrllrrllr : Start := ⟨23,44,33,43,33,50,23,38⟩

private def startrrllrrllrl : Start := ⟨23,33,33,43,33,50,23,38⟩

private def trialrrllrrllrl : Guide :=
  (.cut 2 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,341348102301490749869⟩])
 (.pop 30
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,19,3792576738⟩,⟨2,2,26,3792576651⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,288300765244053705134⟩,⟨0,0,36,288300765244053705135⟩]))))
 (.cut 0 23
 (.pay (.excess 30
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,24,925922⟩,⟨0,0,32,925872⟩])
 (.choose ⟨0,2,1,29,28⟩ [⟨2,2,30,1024250⟩,⟨0,0,32,827526⟩])))
 (.cut 1 33
 (.pay (.excess 30
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,260623888920278343825⟩,⟨0,0,32,232931536286553874667⟩])
 (.pop 32
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,20,63628879130927330⟩,⟨1,1,33,56873479689871595⟩])
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,232927877730483757486⟩]))))
 (.cut 1 38
 (.cut 2 43
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,288300765034489499799⟩,⟨0,0,36,482038874194461774060⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,288312868458488058285⟩,⟨1,1,33,288300765034489499799⟩,⟨0,0,36,482038874194461774256⟩])))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,482038874194461774257⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,288300765034489499799⟩,⟨1,1,33,482038874194461774257⟩,⟨0,0,36,288300773624424092082⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,288300773625749492146⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,288300773624424092082⟩,⟨0,0,36,465894032481616859571⟩])))))
 (.cut 2 47
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,380557005943794749872⟩,⟨0,0,36,351726929737543782705⟩])
 (.pop 27
 (.pop 24
 (.excess 36
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,7014633905⟩,⟨1,1,33,5538238898⟩,⟨0,0,36,5118300437⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,21,3792576735⟩,⟨3,3,27,4917481624⟩,⟨2,2,30,7014633905⟩,⟨1,1,33,5538238898⟩]))
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,20,3792576948⟩,⟨4,4,24,4917481901⟩,⟨3,3,27,4917481624⟩,⟨2,2,30,7014650289⟩,⟨1,1,33,5538259378⟩]))
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,288348061420511498673⟩,⟨1,1,33,288300767577110159794⟩,⟨0,0,36,232945896940530504117⟩]))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,288300765034489499884⟩,⟨0,0,32,347114117543005921718⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,288312868458488058285⟩,⟨2,2,30,288300765034489499884⟩,⟨0,0,33,232945896940530504119⟩])))
 (.pay (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,355186538882453393847⟩,⟨0,0,32,490111295533907907000⟩])))))
 (.cut 2 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,355186546441595834807⟩])
 (.pop 26
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,21,4967813272⟩,⟨2,2,27,7014633906⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,21,288300765240647930007⟩,⟨2,2,27,288300773624424112562⟩,⟨1,1,33,288300773625749533113⟩]))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,29,355186538882452885943⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,20,288300765034489499799⟩,⟨3,3,24,288323285575246991792⟩,⟨2,2,30,288317091615256269239⟩,⟨1,1,33,490111295533907907000⟩])))
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,490111295533907907000⟩,⟨0,1,32,232945905186867712442⟩,⟨0,0,36,232945905186867712443⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,21,288300767577110139314⟩,⟨2,2,30,288350032227709686200⟩,⟨1,1,33,232945905186867712442⟩])))))))))

private theorem proofrrllrrllrl : startrrllrrllrl.Covers :=
  Guide.covers (g := trialrrllrrllrl) Level1.valid (by decide +kernel)

private def startrrllrrllrr : Start := ⟨34,44,33,43,33,50,23,38⟩

private def trialrrllrrllrr : Guide :=
  (.cut 2 35
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,1974176381817004904706234⟩,⟨0,0,36,1974300897339502444179900⟩])
 (.pop 43
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,1974160296651215612965063⟩,⟨0,0,36,1974300954482152531849661⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,1974455447666986376220976⟩]))))
 (.cut 1 38
 (.cut 3 30
 (.cut 2 43
 (.cut 1 33
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1974176381817004904706234⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,1974176381817004904706234⟩,⟨0,0,36,1974300897339502444179902⟩])))
 (.cut 1 35
 (.pay (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,1180852301741006418223266⟩,⟨1,1,24,1180766907304985192177813⟩,⟨0,0,36,1974300954482152531849663⟩]))
 (.cut 2 42
 (.pay (.excess 36
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,169600243430069076130⟩,⟨4,4,24,175364850949076799677⟩,⟨2,2,27,516630742487488295111⟩,⟨1,1,33,516632431749665419711⟩,⟨0,0,36,518938556302575301057⟩])
 (.pop 34
 (.choose ⟨0,3,4,28,24⟩ [⟨4,4,21,288351158885611659554⟩,⟨2,2,27,288356507734870003977⟩,⟨0,0,36,490115519378810962371⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,522397320816396865988⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,522397320816395841990⟩,⟨0,0,36,522397883903788216775⟩])))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,1454840584223841470673342⟩,⟨0,0,36,2139583724239940026659272⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,1454840584223841470673342⟩,⟨0,0,36,2139583786727384856424905⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,522397322053346423241⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,33,522397322053346423243⟩])))))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2182266094612482846650825⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,2139764796266656039727561⟩,⟨0,0,36,2201160173356154639643087⟩]))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,537392620512385724875⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,537392620512385724879⟩,⟨0,0,36,541997832611047490003⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,545464760174020202967⟩])))))

private theorem proofrrllrrllrr : startrrllrrllrr.Covers :=
  Guide.covers (g := trialrrllrrllrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrllr : startrrllrrllr.Covers :=
  Guide.join 0 33 proofrrllrrllrl proofrrllrrllrr (by decide +kernel)

private theorem proofrrllrrll : startrrllrrll.Covers :=
  Guide.join 3 22 proofrrllrrlll proofrrllrrllr (by decide +kernel)

private def startrrllrrlr : Start := ⟨23,44,33,43,51,67,7,38⟩

private def startrrllrrlrl : Start := ⟨23,44,33,43,51,67,7,22⟩

private def startrrllrrlrll : Start := ⟨23,23,33,43,51,67,7,22⟩

private def trialrrllrrlrll : Guide :=
  (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,827392⟩]))

private theorem proofrrllrrlrll : startrrllrrlrll.Covers :=
  Guide.covers (g := trialrrllrrlrll) Level1.valid (by decide +kernel)

private def startrrllrrlrlr : Start := ⟨24,44,33,43,51,67,7,22⟩

private def startrrllrrlrlrl : Start := ⟨24,34,33,43,51,67,7,22⟩

private def startrrllrrlrlrll : Start := ⟨24,34,33,43,51,67,7,7⟩

private def trialrrllrrlrlrll : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930299895966334976⟩]))

private theorem proofrrllrrlrlrll : startrrllrrlrlrll.Covers :=
  Guide.covers (g := trialrrllrrlrlrll) Level1.valid (by decide +kernel)

private def startrrllrrlrlrlr : Start := ⟨24,34,33,43,51,67,8,22⟩

private def startrrllrrlrlrlrl : Start := ⟨24,34,33,38,51,67,8,22⟩

private def trialrrllrrlrlrlrl : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930299895966334976⟩]))
 (.cut 1 33
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,260623888920278061056⟩])
 (.pop 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,56873479689871360⟩])
 (.choose ⟨0,2,1,29,28⟩ [⟨2,2,30,228342086791287095636⟩,⟨0,1,32,347114126961131872455⟩,⟨0,0,36,355186538813767106759⟩]))))
 (.cut 2 59
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,211036160798185218284⟩,⟨0,0,32,347114117543005815258⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,228329983367287951596⟩,⟨0,0,32,347114117543005815259⟩])))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,347114117543005802972⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,19,154532873973288112363⟩,⟨2,2,26,228329983367287951596⟩])))
 (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,232927871683017768960⟩,⟨0,0,20,550077833565935710208⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,550077836795751309547⟩,⟨3,3,24,550077836795751309548⟩,⟨1,1,30,550077842432107688243⟩,⟨0,0,36,550077853292453241298⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,550074757755072004574⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,550074757755072004575⟩,⟨0,0,36,550075883654978847200⟩]))))))
 (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,355186538882486448435⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,20,550077836795751309490⟩,⟨3,4,23,550077836795751309793⟩,⟨2,3,26,232976014763038544347⟩,⟨1,1,30,355186538882486448435⟩,⟨0,0,36,537392620517034107346⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,537392621066924171742⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,550078980223403954652⟩,⟨2,2,23,355223142520848257506⟩])))))))

private theorem proofrrllrrlrlrlrl : startrrllrrlrlrlrl.Covers :=
  Guide.covers (g := trialrrllrrlrlrlrl) Level1.valid (by decide +kernel)

private def startrrllrrlrlrlrr : Start := ⟨24,34,39,43,51,67,8,22⟩

private def startrrllrrlrlrlrrl : Start := ⟨24,34,39,43,51,59,8,22⟩

private def trialrrllrrlrlrlrrl : Guide :=
  (.cut 3 8
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930299895966334976⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,21,262950284619313463459⟩])))
 (.cut 3 15
 (.cut 0 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩]))
 (.cut 3 12
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,550007756604655534080⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,550010861973369840099⟩])))
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,550007767054296158208⟩])
 (.excess 40
 (.choose ⟨0,2,3,27,23⟩ [⟨5,5,21,550027741328171524436⟩,⟨3,3,24,550077572848520401372⟩,⟨0,0,36,550057869256553251300⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,550010862248247763428⟩]))))))
 (.cut 0 29
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,5016387584⟩]))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,3792371712⟩,⟨0,0,20,3792384000⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,3792576748⟩,⟨1,1,27,5118300403⟩,⟨0,0,36,7820091858⟩])))
 (.cut 2 55
 (.pay (.excess 38
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,20,3792576748⟩,⟨1,2,26,5151863223⟩,⟨0,0,32,7820091858⟩])
 (.pop 24
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,30,8004686063⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,7518028224⟩,⟨3,4,23,5051912677⟩,⟨3,3,27,5152575927⟩,⟨2,2,30,7753044421⟩]))))
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,3792400384⟩,⟨0,0,20,5051174912⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,5118300599⟩,⟨2,2,30,7820091858⟩,⟨1,1,33,7887200699⟩,⟨0,0,36,7887200742⟩]))))))
 (.cut 3 16
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930299895966334976⟩])
 (.pop 33
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.excess 40
 (.choose ⟨0,2,3,27,23⟩ [⟨5,5,21,550027741328154747220⟩,⟨4,4,24,550078980223403954412⟩,⟨3,3,27,550077572848520401372⟩,⟨0,0,36,550057869256553251303⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,550010862248247763431⟩])))))
 (.cut 0 32
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,134296350834409960⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,27,134296348200387049⟩,⟨0,0,36,134296350901477866⟩])))
 (.cut 0 33
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,550077853979899761131⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,550077854323497144812⟩,⟨1,1,33,550077853979899761131⟩,⟨0,0,36,550077853567582904813⟩])))
 (.cut 2 55
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,550010862935442637053⟩,⟨0,0,36,550080387941884940782⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,550071098924056101323⟩,⟨1,1,33,550010862935442637053⟩,⟨0,0,36,550080387941884940783⟩])))
 (.cut 3 21
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,550074758098753339888⟩,⟨0,0,36,550080387941884940768⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,550074758098753339889⟩,⟨1,1,33,550075883655062802930⟩,⟨0,0,36,550080387941884940787⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,550080387941884940788⟩]))))))))))

private theorem proofrrllrrlrlrlrrl : startrrllrrlrlrlrrl.Covers :=
  Guide.covers (g := trialrrllrrlrlrlrrl) Level1.valid (by decide +kernel)

private def startrrllrrlrlrlrrr : Start := ⟨24,34,39,43,60,67,8,22⟩

private def trialrrllrrlrlrlrrr : Guide :=
  (.cut 3 8
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930299895966334976⟩])
 (.choose ⟨0,1,5,25,9⟩ [⟨5,5,21,550027739266418466976⟩])))
 (.cut 3 12
 (.pay (.pop 33
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,3,24,262930313850300354560⟩,⟨0,0,28,262930299831409659904⟩])))
 (.cut 0 24
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,5168644404⟩])
 (.choose ⟨0,5,3,35,35⟩ [⟨4,4,24,8004686300⟩,⟨2,3,26,5168644335⟩,⟨1,2,29,5168644330⟩,⟨0,0,32,7752966647⟩])))
 (.cut 0 29
 (.cut 3 21
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3791650816⟩])
 (.excess 40
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,20,3792617708⟩,⟨3,4,23,5051912668⟩,⟨2,2,26,5119021299⟩,⟨1,1,33,7820124626⟩,⟨0,0,36,7820091896⟩])
 (.pop 25
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,889192448⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,3792617708⟩,⟨4,4,24,5051912668⟩,⟨3,3,27,5152575795⟩,⟨1,1,30,7752966649⟩,⟨0,0,36,7820247546⟩])))))
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,3793620992⟩,⟨0,0,20,3793592320⟩])
 (.choose ⟨0,1,1,27,26⟩ [⟨3,3,21,5152575795⟩,⟨2,2,30,7820153298⟩,⟨0,0,32,7820173798⟩]))))
 (.cut 0 33
 (.pay (.excess 40
 (.choose ⟨0,4,3,33,33⟩ [⟨5,5,21,550077841949713109473⟩,⟨2,3,23,232976859394127827451⟩,⟨1,2,29,232945907732123095548⟩,⟨0,0,32,588133551618710643197⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,550077841949713109473⟩,⟨3,3,24,232976859394161381883⟩,⟨1,1,30,588133551618710643199⟩,⟨0,0,36,588133551618710643200⟩])))
 (.cut 3 15
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,262930314674816684032⟩])
 (.choose ⟨0,1,2,26,23⟩ [⟨4,4,20,550077575116263264732⟩,⟨3,3,27,588131584592660402691⟩,⟨0,0,36,588131583905348190707⟩])))
 (.cut 3 21
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,588131583905348190707⟩]))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,588131582668397609476⟩])))))))))

private theorem proofrrllrrlrlrlrrr : startrrllrrlrlrlrrr.Covers :=
  Guide.covers (g := trialrrllrrlrlrlrrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlrlrlrr : startrrllrrlrlrlrr.Covers :=
  Guide.join 2 59 proofrrllrrlrlrlrrl proofrrllrrlrlrlrrr (by decide +kernel)

private theorem proofrrllrrlrlrlr : startrrllrrlrlrlr.Covers :=
  Guide.join 1 38 proofrrllrrlrlrlrl proofrrllrrlrlrlrr (by decide +kernel)

private theorem proofrrllrrlrlrl : startrrllrrlrlrl.Covers :=
  Guide.join 3 7 proofrrllrrlrlrll proofrrllrrlrlrlr (by decide +kernel)

private def startrrllrrlrlrr : Start := ⟨35,44,33,43,51,67,7,22⟩

private def startrrllrrlrlrrl : Start := ⟨35,44,33,37,51,67,7,22⟩

private def trialrrllrrlrlrrl : Guide :=
  (.cut 2 59
 (.cut 3 11
 (.pay (.excess 30
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,1520829187076619988922554⟩])
 (.excess 32
 (.choose ⟨0,2,3,27,23⟩ [⟨3,3,21,1412176703395995123851425⟩,⟨0,0,36,1667347143506969915847173⟩])
 (.choose ⟨0,1,5,25,15⟩ [⟨3,3,20,1076888683109567368405153⟩]))))
 (.cut 3 15
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1520953782538010914222597⟩])
 (.pop 43
 (.choose ⟨0,1,4,25,20⟩ [⟨3,3,19,1076888683394134721568930⟩,⟨2,2,30,2253166161090384554127559⟩])
 (.excess 34
 (.choose ⟨0,1,4,25,20⟩ [⟨3,5,19,1076888711260086062424225⟩,⟨2,2,23,1077297990514437060788383⟩])
 (.choose ⟨0,1,5,25,17⟩ [⟨3,3,19,1076888711260088780333217⟩])))))
 (.cut 3 17
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2446539919023470589800968⟩])
 (.excess 34
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,19,1077300296357446274482335⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,3,19,1077300296357446274482337⟩,⟨2,2,30,1077051333148264264135176⟩]))))
 (.cut 2 53
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1454842957620845094924810⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,1454840651777835882246590⟩,⟨1,1,33,1454842957620845095981513⟩,⟨0,0,36,2182266112345681258381835⟩])))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2182266098834607497310730⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,1440673552329229478949053⟩,⟨1,1,30,1454842957620845094924810⟩,⟨0,0,36,2201160176452379384513037⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,537392621543178928654⟩,⟨0,0,36,537392621543178928655⟩])))))))
 (.cut 3 16
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2446539918460520636379664⟩])
 (.pop 43
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,19,1077311908607679192072721⟩,⟨2,2,26,1077296906836326564524231⟩])
 (.excess 34
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,1077310651564069616685215⟩,⟨2,2,23,1077313008072583513444538⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,3,19,1077310756835719781618197⟩,⟨2,2,30,1667500483779302814454280⟩])))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,2201160171385829802668557⟩,⟨0,0,36,2201160171386173400052247⟩])
 (.pop 43
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,21,935646664937320131358919⟩,⟨1,1,33,2409025003389903679812109⟩,⟨0,0,36,2408944298884581200523801⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,2182266100527723553268234⟩,⟨1,1,33,2201160171390027329229325⟩,⟨0,0,36,2201160177020351698539034⟩]))))))

private theorem proofrrllrrlrlrrl : startrrllrrlrlrrl.Covers :=
  Guide.covers (g := trialrrllrrlrlrrl) Level1.valid (by decide +kernel)

private def startrrllrrlrlrrr : Start := ⟨35,44,38,42,51,67,7,22⟩

private def startrrllrrlrlrrrl : Start := ⟨35,39,38,42,51,67,8,8⟩

private def trialrrllrrlrlrrrl : Guide :=
  (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,622729364339489009664⟩,⟨0,0,32,625035770023778217984⟩])
 (.pop 35
 (.choose ⟨0,1,5,25,9⟩ [⟨5,5,21,263015602761930727953⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,468228311336014184991⟩]))))

private theorem proofrrllrrlrlrrrl : startrrllrrlrlrrrl.Covers :=
  Guide.covers (g := trialrrllrrlrlrrrl) Level1.valid (by decide +kernel)

private def startrrllrrlrlrrrr : Start := ⟨35,39,38,42,51,67,9,22⟩

private def startrrllrrlrlrrrrl : Start := ⟨35,39,38,42,51,59,9,22⟩

private def trialrrllrrlrlrrrrl : Guide :=
  (.cut 3 15
 (.cut 1 40
 (.cut 3 11
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,629648582216990355456⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,468185246901527425571⟩])))
 (.cut 2 55
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,19,612350818651999011345⟩,⟨1,1,26,618116833896131489991⟩,⟨0,0,36,618116833896132542990⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,537392625325283508620⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,468200446552350425484⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,480910167650827035021⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,537392625325283508620⟩,⟨0,0,36,537403321374398513549⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,468228031097987457421⟩])))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,468200446552551752076⟩,⟨0,0,36,537392625327565242765⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,468200446552551514509⟩])))
 (.cut 3 14
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,468201290978421649796⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,262981261096818586148⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,4,20,262984915667308773376⟩,⟨0,0,24,262981250582736535552⟩])))))
 (.cut 1 40
 (.cut 2 53
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,522400986590697271755⟩,⟨0,0,36,537392625325283553743⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,33,537392625325283520971⟩,⟨0,0,36,634185677366590517797⟩])))
 (.cut 2 55
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,537392625325283537359⟩,⟨0,0,36,634243661211792867879⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,522420971314043728395⟩,⟨1,1,33,537392625325283537359⟩,⟨0,0,36,634243661211793265192⟩])))
 (.cut 3 20
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,537392625325283508778⟩,⟨0,0,36,634248727761374057003⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,537392625325283508750⟩,⟨1,1,33,634248727761373659690⟩,⟨0,0,36,634248727761374057003⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,634243661211793265196⟩,⟨0,0,36,634243661211793265197⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,634261676574656778798⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,537392625327565242894⟩,⟨1,1,33,634261676574656774695⟩,⟨0,0,36,634261676574657122863⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,634261676574741008935⟩,⟨0,0,36,634261676574741008943⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,20,645786950009062539711⟩,⟨3,4,23,645765839385809265097⟩,⟨3,3,27,645783572310063628814⟩,⟨2,2,30,645790891620809187889⟩,⟨1,1,33,645790891620809478700⟩]))))))

private theorem proofrrllrrlrlrrrrl : startrrllrrlrlrrrrl.Covers :=
  Guide.covers (g := trialrrllrrlrlrrrrl) Level1.valid (by decide +kernel)

private def startrrllrrlrlrrrrr : Start := ⟨35,39,38,42,60,67,9,22⟩

private def trialrrllrrlrlrrrrr : Guide :=
  (.cut 3 9
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,649253031632959438848⟩])
 (.choose ⟨0,1,4,25,14⟩ [⟨4,4,21,651554090804520448564⟩])))
 (.cut 3 16
 (.cut 1 39
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,537392625050404549174⟩]))
 (.cut 2 63
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,634261676574539334198⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,532800642557306241591⟩,⟨2,2,30,537392625327363883574⟩,⟨0,0,33,634261676574539682347⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,493587238615051833912⟩])))
 (.cut 1 41
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,468228029863201772075⟩]))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,493587235591394857528⟩])))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,537398250564210561561⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,618116833896131490314⟩,⟨1,1,30,634238031712257602063⟩,⟨0,0,36,537398250564210561593⟩])))
 (.cut 2 63
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,634261676574539682362⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,27,634261676574539338299⟩,⟨1,1,33,634261676574539682362⟩,⟨0,0,36,634261676574539682364⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,634261676574741008956⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,645790891620809478715⟩,⟨1,1,30,645790891620809478717⟩,⟨0,0,36,493587238614196195902⟩]))))
 (.cut 1 41
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,634261676574539682364⟩,⟨0,0,36,664219616897761710655⟩]))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,664244955830502462012⟩,⟨0,0,36,664244955830502462015⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,645767246760692818446⟩,⟨3,4,23,645790891620809187899⟩,⟨2,3,26,664244955830619902529⟩,⟨2,2,30,664244955830619902524⟩]))))))))

private theorem proofrrllrrlrlrrrrr : startrrllrrlrlrrrrr.Covers :=
  Guide.covers (g := trialrrllrrlrlrrrrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlrlrrrr : startrrllrrlrlrrrr.Covers :=
  Guide.join 2 59 proofrrllrrlrlrrrrl proofrrllrrlrlrrrrr (by decide +kernel)

private theorem proofrrllrrlrlrrr : startrrllrrlrlrrr.Covers :=
  Guide.join 3 8 proofrrllrrlrlrrrl proofrrllrrlrlrrrr (by decide +kernel)

private theorem proofrrllrrlrlrr : startrrllrrlrlrr.Covers :=
  Guide.join 1 37 proofrrllrrlrlrrl proofrrllrrlrlrrr (by decide +kernel)

private theorem proofrrllrrlrlr : startrrllrrlrlr.Covers :=
  Guide.join 0 34 proofrrllrrlrlrl proofrrllrrlrlrr (by decide +kernel)

private theorem proofrrllrrlrl : startrrllrrlrl.Covers :=
  Guide.join 0 23 proofrrllrrlrll proofrrllrrlrlr (by decide +kernel)

private def startrrllrrlrr : Start := ⟨23,44,33,43,51,67,23,38⟩

private def trialrrllrrlrr : Guide :=
  (.cut 0 33
 (.cut 1 38
 (.cut 2 59
 (.cut 1 37
 (.pay (.excess 30
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,550077836795751309490⟩])
 (.excess 34
 (.choose ⟨0,2,1,29,29⟩ [⟨3,3,27,550077836795751309502⟩,⟨1,2,29,550077836795751309494⟩,⟨0,0,32,618116833899421205058⟩])
 (.pop 23
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1954269⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,232953772809714016401⟩,⟨3,3,24,232931536286553874667⟩,⟨2,2,30,550077836795751309548⟩,⟨1,1,33,618116833899421377090⟩,⟨0,0,36,550077858103991476803⟩])))))
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,550077858103991304772⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,550077836795751309494⟩,⟨1,1,27,550077858103991304773⟩,⟨0,0,36,588133556430248706514⟩]))))
 (.cut 2 66
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,355186538882452886085⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,20,550077836795751309490⟩,⟨3,4,23,550077836795751309494⟩,⟨2,3,26,550094465127617233474⟩,⟨1,1,29,355186554554370064965⟩,⟨0,0,36,588133551618710643154⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,588133551343765611077⟩])
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,24,355250730849060094533⟩,⟨0,0,29,588133551618710643154⟩])))))
 (.cut 2 54
 (.pay (.excess 38
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,19,550077841399956250806⟩,⟨2,4,22,550094465127617233474⟩,⟨1,2,25,550077858103991304773⟩,⟨0,0,32,588133556430248706514⟩])
 (.excess 40
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,24,550077858103991304774⟩,⟨1,1,33,588133556430248706514⟩,⟨0,0,36,588133556430248706631⟩])
 (.pop 29
 (.pop 24
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,27,8994783814⟩,⟨2,2,30,8994783685⟩,⟨1,1,33,8994783816⟩,⟨0,0,36,8994677321⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,7518028224⟩,⟨3,4,23,8994955850⟩,⟨3,3,27,8994972230⟩,⟨2,2,30,8994972101⟩]))
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,550077858103991493195⟩,⟨0,0,36,588133551894763434572⟩])))))
 (.cut 2 60
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,550077858103991304773⟩])
 (.excess 40
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,550094465127617233474⟩,⟨1,1,30,588133556430248706514⟩,⟨0,0,36,588133556430248706631⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,20,550094465127617233474⟩,⟨3,3,23,550077858103991304774⟩,⟨2,2,30,588133556430248706514⟩,⟨1,1,33,588133556430248706637⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,588133551618710643154⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,19,550077858103991304773⟩,⟨2,2,26,588133556430248706514⟩,⟨1,1,33,588133556430248706638⟩]))))))
 (.cut 1 33
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2182266098271657543889082⟩])
 (.pop 43
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2182266128390442124603591⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,27,2531854956890299514515989⟩,⟨0,0,36,2201292761862459385213519⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,2408939719568185094860999⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,2252829439033174215966919⟩,⟨1,1,24,2531806563469711846961351⟩,⟨0,0,36,2408944331254203522249296⟩])))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,537424998037447275089⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,21,618128658728838000839⟩,⟨1,1,33,618129503359926563409⟩,⟨0,0,36,537424998037447275090⟩])))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,537424998037447275090⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,618129503359926563015⟩,⟨2,2,30,537424998037447275089⟩,⟨1,1,33,537424998037447275090⟩,⟨0,0,36,537392628415125549651⟩])))
 (.cut 2 54
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,542039217953839071828⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,20,465944146570397434313⟩,⟨4,4,24,537425279860635681227⟩,⟨1,1,27,689612888999819825619⟩])))
 (.cut 2 61
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,691919013552729707095⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,30,542039217953839600212⟩,⟨0,0,36,696534358745770467929⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,696534358127379063389⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,20,689612888999819825745⟩,⟨3,4,23,542037247147966308946⟩,⟨2,3,26,698836542580370809427⟩,⟨1,1,30,698836542580370809431⟩]))))))))))

private theorem proofrrllrrlrr : startrrllrrlrr.Covers :=
  Guide.covers (g := trialrrllrrlrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrlr : startrrllrrlr.Covers :=
  Guide.join 3 22 proofrrllrrlrl proofrrllrrlrr (by decide +kernel)

private theorem proofrrllrrl : startrrllrrl.Covers :=
  Guide.join 2 50 proofrrllrrll proofrrllrrlr (by decide +kernel)

private def startrrllrrr : Start := ⟨23,44,44,54,33,67,7,38⟩

private def startrrllrrrl : Start := ⟨23,33,44,54,44,67,9,21⟩

private def startrrllrrrll : Start := ⟨23,25,44,54,44,67,9,21⟩

private def trialrrllrrrll : Guide :=
  (.pay (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3389214720⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,889192448⟩])))

private theorem proofrrllrrrll : startrrllrrrll.Covers :=
  Guide.covers (g := trialrrllrrrll) Level1.valid (by decide +kernel)

private def startrrllrrrlr : Start := ⟨26,33,44,54,44,67,9,21⟩

private def startrrllrrrlrl : Start := ⟨26,33,44,51,44,55,9,21⟩

private def trialrrllrrrlrl : Guide :=
  (.cut 3 9
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,645793707402291708511⟩]))))
 (.cut 1 47
 (.cut 2 49
 (.cut 3 11
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.excess 44
 (.choose ⟨0,1,2,25,22⟩ [⟨5,5,21,288300780707479851617⟩,⟨4,4,24,288300781394842432098⟩])
 (.choose ⟨0,1,3,25,17⟩ [⟨5,5,21,288300780707479851617⟩])))))
 (.cut 3 16
 (.cut 0 26
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩]))
 (.cut 0 30
 (.cut 1 45
 (.cut 3 13
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,5016387584⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,9162429027⟩])))
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,8740929536⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,8994656868⟩]))))
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,8908701696⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,9229881957⟩]))))
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295021832765440⟩])
 (.pop 32
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,21,134300062844011110⟩,⟨3,3,24,134296351991865626⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,645793708708733432423⟩]))))))
 (.cut 2 47
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,645793707058694218170⟩])
 (.excess 44
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,21,550077852051476189618⟩,⟨2,2,27,645793707058694218344⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨4,4,21,550077852051476189801⟩,⟨3,3,27,645793707058694218344⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,645793707058694218346⟩])
 (.excess 44
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,645793707058694218344⟩,⟨1,1,33,645793709670034362987⟩,⟨0,0,36,645793709670034362988⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,645793709668859957868⟩])))))))
 (.cut 3 10
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,21,288300781394842432109⟩]))))
 (.cut 3 12
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295021832765440⟩])
 (.pop 29
 (.excess 44
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.choose ⟨0,1,3,25,19⟩ [⟨4,5,20,8910881390⟩,⟨4,4,24,8910881253⟩]))
 (.choose ⟨0,1,2,25,22⟩ [⟨5,5,21,8910881391⟩,⟨4,4,24,8910881392⟩]))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,645793707057518551665⟩]))))
 (.cut 3 15
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295022000537600⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,645793709668860080754⟩]))))
 (.cut 3 20
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,550077836939917000704⟩,⟨0,0,20,550077836938390274048⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.choose ⟨0,2,3,27,23⟩ [⟨5,5,21,550077864358990586290⟩,⟨3,3,24,645793707058694218356⟩,⟨0,0,36,645793709668860084844⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,726517920441464520704⟩,⟨0,0,20,645793707054849851392⟩])))))))
 (.cut 3 19
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,5016387584⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.excess 46
 (.choose ⟨0,1,2,26,23⟩ [⟨4,5,20,10555445879⟩,⟨3,3,24,8994972280⟩,⟨0,0,36,9230008940⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,9230008953⟩])))))
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,5150605312⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,21,10555445864⟩,⟨4,4,24,10555445867⟩,⟨2,2,27,9229886060⟩]))))))

private theorem proofrrllrrrlrl : startrrllrrrlrl.Covers :=
  Guide.covers (g := trialrrllrrrlrl) Level1.valid (by decide +kernel)

private def startrrllrrrlrr : Start := ⟨26,33,44,51,56,67,9,21⟩

private def trialrrllrrrlrr : Guide :=
  (.cut 3 9
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,21,550077857760310018682⟩]))))
 (.cut 1 47
 (.cut 3 13
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930295014786334720⟩])
 (.pop 27
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.excess 44
 (.choose ⟨0,3,4,28,24⟩ [⟨4,4,21,8910881403⟩,⟨2,2,27,9162740344⟩,⟨0,0,36,8693129852⟩])
 (.choose ⟨0,2,3,27,23⟩ [⟨5,5,21,8910881403⟩,⟨4,4,24,9162728061⟩,⟨3,3,27,9162740344⟩,⟨0,0,36,7820714622⟩])))
 (.choose ⟨0,2,3,27,23⟩ [⟨5,5,21,550077857760310018687⟩,⟨4,4,24,550077858791186244224⟩,⟨3,3,27,645793707058694214273⟩,⟨0,0,36,588133549007371149954⟩]))))
 (.cut 1 45
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,550077833840812883968⟩,⟨0,0,20,232905075852035751936⟩])
 (.excess 42
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,20,550094465127617405506⟩,⟨3,4,23,645793707058694214213⟩,⟨2,3,26,645793707058694214275⟩,⟨1,1,30,588133556430248891012⟩,⟨0,0,36,664244955830368359020⟩])
 (.pop 32
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,150907430151397954⟩,⟨4,4,24,157664478859907653⟩,⟨2,2,27,56894787930051205⟩,⟨1,1,33,143590042829607558⟩,⟨0,0,36,143591828361126508⟩])
 (.choose ⟨0,2,3,27,24⟩ [⟨4,4,20,550077860990914142855⟩,⟨3,3,27,645793708502558462595⟩,⟨2,2,30,588133559523380580996⟩,⟨0,0,36,588133559179783201388⟩])))))
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,32788182990848⟩,⟨0,0,20,13886484905984⟩])
 (.choose ⟨0,3,2,31,29⟩ [⟨3,3,27,38491901940357⟩,⟨2,2,30,37804707172998⟩,⟨0,0,32,39590239437420⟩])))))
 (.cut 3 18
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,5016387584⟩])
 (.excess 46
 (.choose ⟨0,3,2,31,29⟩ [⟨3,3,27,8994968197⟩,⟨2,2,30,9229849222⟩,⟨0,0,32,7820837512⟩])
 (.pop 27
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.excess 48
 (.choose ⟨0,2,1,29,28⟩ [⟨2,2,30,9230115465⟩,⟨0,0,32,9666331257⟩])
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,9666331257⟩])))
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,6814204537⟩])))))
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,7751073792⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,9229881990⟩,⟨2,2,23,9230123656⟩]))))))

private theorem proofrrllrrrlrr : startrrllrrrlrr.Covers :=
  Guide.covers (g := trialrrllrrrlrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrrlr : startrrllrrrlr.Covers :=
  Guide.join 2 55 proofrrllrrrlrl proofrrllrrrlrr (by decide +kernel)

private theorem proofrrllrrrl : startrrllrrrl.Covers :=
  Guide.join 0 25 proofrrllrrrll proofrrllrrrlr (by decide +kernel)

private def startrrllrrrr : Start := ⟨23,33,44,54,44,67,22,33⟩

private def startrrllrrrrl : Start := ⟨23,23,44,54,44,67,22,33⟩

private def trialrrllrrrrl : Guide :=
  (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,2089470⟩]))

private theorem proofrrllrrrrl : startrrllrrrrl.Covers :=
  Guide.covers (g := trialrrllrrrrl) Level1.valid (by decide +kernel)

private def startrrllrrrrr : Start := ⟨24,33,44,54,44,67,22,33⟩

private def startrrllrrrrrl : Start := ⟨24,33,44,53,44,45,22,33⟩

private def trialrrllrrrrrl : Guide :=
  (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,689615422894209552973⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,20,550077858103991493190⟩,⟨2,2,27,588133556430248895114⟩])))

private theorem proofrrllrrrrrl : startrrllrrrrrl.Covers :=
  Guide.covers (g := trialrrllrrrrrl) Level1.valid (by decide +kernel)

private def startrrllrrrrrr : Start := ⟨24,33,44,53,46,67,22,33⟩

private def startrrllrrrrrrl : Start := ⟨24,33,44,53,46,56,22,33⟩

private def trialrrllrrrrrrl : Guide :=
  (.cut 1 48
 (.cut 3 27
 (.cut 2 51
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,588133556430248894906⟩,⟨0,0,32,689615422894209552973⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,588158330488807019085⟩,⟨1,1,33,588133560690856481419⟩,⟨0,0,36,588133561240612299404⟩])))
 (.cut 1 47
 (.pay (.excess 42
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,27,41103242089037⟩,⟨0,0,32,41652997907083⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,36842634502579⟩,⟨3,3,24,36842634502586⟩,⟨2,2,30,41103242089099⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,8995005068⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,21,8994972298⟩,⟨3,3,27,8995005067⟩,⟨2,2,30,8995005068⟩])))))
 (.cut 1 47
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,689615422894209552973⟩])
 (.pop 26
 (.excess 44
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,8994972230⟩,⟨3,4,23,8994972101⟩,⟨2,2,27,10035225174⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,21,8994972101⟩,⟨3,3,27,10035225174⟩,⟨2,2,30,10035225227⟩,⟨1,1,33,10169475724⟩]))
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,550077858103991493261⟩,⟨3,4,23,588133556430248895118⟩,⟨3,3,27,588158330488807019085⟩,⟨2,2,30,588133560690856735371⟩]))))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,8995005068⟩,⟨0,0,32,8995005071⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,27,8995005068⟩,⟨1,1,33,7887708816⟩,⟨0,0,36,7887987345⟩])))))
 (.pay (.excess 44
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,29,588133561240612299411⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,588133556430249190030⟩,⟨3,4,23,588133560690856747668⟩,⟨2,2,27,588133561240612553363⟩]))))
 (.cut 0 24
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,8558469593⟩]))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,20,10035188301⟩,⟨1,2,26,10169664140⟩,⟨0,0,32,10169680528⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,30,10169664140⟩,⟨1,1,33,10169680528⟩,⟨0,0,36,10169688721⟩])))
 (.cut 1 51
 (.pay (.excess 46
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,20,10035442315⟩,⟨1,2,23,10169664140⟩,⟨0,0,32,10169680528⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,10035442315⟩,⟨3,3,24,10169664140⟩,⟨2,2,30,10169680528⟩])))
 (.pay (.excess 50
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,20,10169664140⟩,⟨2,3,26,10169680528⟩,⟨1,2,29,10169688721⟩,⟨0,0,32,10169684629⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,21,10169664140⟩,⟨3,3,27,10169680528⟩,⟨2,2,30,10169688721⟩])))))))

private theorem proofrrllrrrrrrl : startrrllrrrrrrl.Covers :=
  Guide.covers (g := trialrrllrrrrrrl) Level1.valid (by decide +kernel)

private def startrrllrrrrrrr : Start := ⟨24,33,44,53,57,67,22,33⟩

private def trialrrllrrrrrrr : Guide :=
  (.cut 1 48
 (.cut 3 27
 (.cut 2 62
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,588133556430248927822⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,588140874779643372102⟩,⟨2,2,24,588158330488807019085⟩,⟨1,1,33,588133561240612299414⟩,⟨0,0,36,588133561240612299415⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,41652997907096⟩,⟨0,0,32,41652997907095⟩])
 (.excess 46
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,41103242089037⟩,⟨1,1,30,41652997907097⟩,⟨0,0,36,41651823501978⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,20,41103242089037⟩,⟨3,3,27,41652997907099⟩,⟨2,2,30,41652997907097⟩,⟨1,1,33,41651823501980⟩])))))
 (.cut 1 47
 (.pay (.excess 42
 (.choose ⟨0,1,3,27,27⟩ [⟨2,5,18,588133556430248890834⟩,⟨1,4,21,588133556430248899143⟩,⟨1,2,25,698841047280633832014⟩,⟨0,0,32,696534641320292274845⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,689615422894209552973⟩,⟨3,3,24,588133556430248927822⟩,⟨2,2,30,588133561240612299414⟩,⟨1,1,33,588133561240612299415⟩,⟨0,0,36,588133561239438226078⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,7820092064⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,8995005083⟩,⟨3,3,24,8995005080⟩,⟨1,1,30,7820931742⟩,⟨0,0,36,7820878497⟩])))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,588133561239438217890⟩,⟨0,0,32,588133561239438226078⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,588133561240612299427⟩,⟨2,2,30,588133561240612623010⟩,⟨1,1,33,588133561239438226078⟩,⟨0,0,36,588133561101999268516⟩]))))
 (.cut 0 24
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,10135528101⟩]))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,10169733783⟩,⟨0,0,32,10169746080⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,10169410126⟩,⟨2,2,27,10169733783⟩,⟨1,1,33,10169746078⟩,⟨0,0,36,10169746086⟩])))
 (.cut 2 64
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,10169746087⟩])
 (.excess 50
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,21,10169725595⟩,⟨2,2,27,10169746076⟩,⟨1,1,33,10169746086⟩,⟨0,0,36,10169750184⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,20,10169725580⟩,⟨4,4,24,10169725593⟩,⟨3,3,27,10169746076⟩,⟨2,2,30,10169746065⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,10169746078⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,10169725593⟩,⟨3,3,23,10169746076⟩,⟨2,2,30,10169746086⟩])))))))

private theorem proofrrllrrrrrrr : startrrllrrrrrrr.Covers :=
  Guide.covers (g := trialrrllrrrrrrr) Level1.valid (by decide +kernel)

private theorem proofrrllrrrrrr : startrrllrrrrrr.Covers :=
  Guide.join 2 56 proofrrllrrrrrrl proofrrllrrrrrrr (by decide +kernel)

private theorem proofrrllrrrrr : startrrllrrrrr.Covers :=
  Guide.join 2 45 proofrrllrrrrrl proofrrllrrrrrr (by decide +kernel)

private theorem proofrrllrrrr : startrrllrrrr.Covers :=
  Guide.join 0 23 proofrrllrrrrl proofrrllrrrrr (by decide +kernel)

private theorem proofrrllrrr : startrrllrrr.Covers :=
  Guide.join 3 21 proofrrllrrrl proofrrllrrrr (by decide +kernel)

private theorem proofrrllrr : startrrllrr.Covers :=
  Guide.join 1 43 proofrrllrrl proofrrllrrr (by decide +kernel)

private theorem proofrrllr : startrrllr.Covers :=
  Guide.join 0 22 proofrrllrl proofrrllrr (by decide +kernel)

private theorem proofrrll : startrrll.Covers :=
  Guide.join 1 32 proofrrlll proofrrllr (by decide +kernel)

private def startrrlr : Start := ⟨21,44,8,56,68,118,3,38⟩

private def startrrlrl : Start := ⟨21,44,8,17,68,118,3,38⟩

private def trialrrlrl : Guide :=
  (.pay (.excess 14
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 41
 (.choose ⟨0,1,5,27,27⟩ [⟨1,3,17,0⟩,⟨0,0,29,344807690895483732267⟩])
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1412332301907901366140928⟩]))))

private theorem proofrrlrl : startrrlrl.Covers :=
  Guide.covers (g := trialrrlrl) Level1.valid (by decide +kernel)

private def startrrlrr : Start := ⟨21,44,18,56,68,118,3,38⟩

private def startrrlrrl : Start := ⟨21,44,18,25,68,118,4,38⟩

private def trialrrlrrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,1,5,29,29⟩ [⟨0,0,17,3216716906110122759721641⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,18,1068040156404434187489961⟩])))

private theorem proofrrlrrl : startrrlrrl.Covers :=
  Guide.covers (g := trialrrlrrl) Level1.valid (by decide +kernel)

private def startrrlrrr : Start := ⟨21,44,26,56,68,118,4,38⟩

private def startrrlrrrl : Start := ⟨21,22,26,56,68,118,6,38⟩

private def trialrrlrrrl : Guide :=
  (.pay (.choose ⟨0,1,4,29,29⟩ [⟨0,0,17,682⟩]))

private theorem proofrrlrrrl : startrrlrrrl.Covers :=
  Guide.covers (g := trialrrlrrrl) Level1.valid (by decide +kernel)

private def startrrlrrrr : Start := ⟨23,44,26,56,68,118,6,38⟩

private def startrrlrrrrl : Start := ⟨23,44,26,40,68,118,6,38⟩

private def startrrlrrrrll : Start := ⟨23,44,26,40,68,93,6,38⟩

private def startrrlrrrrlll : Start := ⟨23,44,26,40,68,93,6,6⟩

private def trialrrlrrrrlll : Guide :=
  (.pay (.pop 41
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,116473516479966347264⟩])
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,1412778675387558810092203⟩])))

private theorem proofrrlrrrrlll : startrrlrrrrlll.Covers :=
  Guide.covers (g := trialrrlrrrrlll) Level1.valid (by decide +kernel)

private def startrrlrrrrllr : Start := ⟨23,44,26,40,68,93,7,38⟩

private def startrrlrrrrllrl : Start := ⟨23,44,26,40,68,93,7,22⟩

private def trialrrlrrrrllrl : Guide :=
  (.cut 0 23
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,2793472⟩]))
 (.cut 1 33
 (.cut 0 32
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,191981476144619520⟩]))
 (.cut 1 29
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,3254505063315453038465711⟩,⟨0,0,32,3268675622373000724779698⟩]))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,3268675622373000724779698⟩])
 (.pop 42
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,20,3220914693308396286771881⟩,⟨1,2,23,3221448498217390254494383⟩,⟨0,0,32,3282846181431304325386930⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,3287565088305304140718770⟩,⟨0,0,32,3282848486148482502697650⟩]))))
 (.cut 2 74
 (.pay (.pop 43
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,3306463779860481747731130⟩])
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,3306462626657983487779517⟩,⟨0,0,36,3306462626657983487779407⟩])))
 (.pay (.pop 43
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,3330081378289727893664446⟩])
 (.choose ⟨0,2,1,29,29⟩ [⟨3,3,27,3330080225087561515664050⟩,⟨0,0,29,3330080224806098336211145⟩])))))))
 (.cut 2 80
 (.cut 3 7
 (.pay (.excess 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,3334804898222280041037824⟩,⟨0,4,20,3339528417908472867192832⟩,⟨0,0,24,3344251937593978498580480⟩])
 (.choose ⟨0,1,5,27,9⟩ [⟨5,5,21,1077514872647642650415293⟩,⟨0,0,32,3306463713152355881738949⟩])))
 (.cut 0 33
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,786356658116562518016⟩]))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,786377801175193600714⟩,⟨0,0,28,786436066495372706254⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,19,786348808496493564104⟩,⟨2,4,22,825693380741109060299⟩,⟨2,2,26,825693381497392448202⟩])))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,825693382725769940992⟩,⟨0,0,20,825693381497207898112⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,3400934173577466325213882⟩])
 (.choose ⟨0,1,4,26,22⟩ [⟨3,5,19,3405048941982952702276271⟩,⟨2,2,22,3405658697847301275841199⟩,⟨0,0,36,3400934169355342177891027⟩])))
 (.cut 3 14
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,830306194927555179220⟩,⟨0,0,32,830306194790116225747⟩])
 (.pop 34
 (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,262930328353597554688⟩])
 (.choose ⟨0,2,3,29,23⟩ [⟨5,5,21,831459679382300045999⟩,⟨4,4,24,831459679382300062394⟩,⟨3,3,27,831459116432346641109⟩,⟨0,0,32,825653976375193502195⟩]))
 (.choose ⟨0,2,1,29,28⟩ [⟨2,2,30,838374956601185223382⟩,⟨0,0,32,838379460072433332952⟩]))))
 (.cut 3 20
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,830306194790116225755⟩])
 (.choose ⟨0,2,1,29,29⟩ [⟨3,3,27,813012372358452474448⟩,⟨0,0,29,848757160988862436060⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,813008150096799064787⟩])
 (.pop 34
 (.choose ⟨0,1,3,26,23⟩ [⟨3,5,19,831459116432346640842⟩,⟨3,4,23,831459116432346640977⟩,⟨2,2,26,831457427582738109153⟩,⟨0,0,36,825653976375478850141⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,20,532853009688942060218⟩,⟨3,4,23,813012372358452474449⟩,⟨2,2,26,851057094191846601427⟩,⟨1,1,33,851064412541241078499⟩,⟨0,0,36,851064412541241078501⟩])))))))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,3519022166008814656975590⟩])
 (.pop 29
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,3792576512⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,20,3400934165976955413500650⟩,⟨3,4,23,3306463777891531805594346⟩,⟨1,2,26,3519022166008814656975590⟩,⟨0,0,32,3533192725066637221192427⟩]))))
 (.cut 3 20
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,822233739985103618048⟩])
 (.pop 33
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,786356658116562518016⟩])
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,851063005922355753692⟩]))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,866055488875847929856⟩])
 (.choose ⟨0,1,3,26,24⟩ [⟨3,5,19,866055489219445314278⟩,⟨1,1,22,866055489082006360816⟩,⟨0,0,36,869515098020757033713⟩])))
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,870668301206499020800⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,19,870668301412657451760⟩])))))))))

private theorem proofrrlrrrrllrl : startrrlrrrrllrl.Covers :=
  Guide.covers (g := trialrrlrrrrllrl) Level1.valid (by decide +kernel)

private def startrrlrrrrllrr : Start := ⟨23,44,26,40,68,93,23,38⟩

private def trialrrlrrrrllrr : Guide :=
  (.cut 1 29
 (.pay (.pop 23
 (.choose ⟨0,5,1,45,45⟩ [⟨0,0,21,2793698⟩])
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,3575704402234675571626740⟩,⟨0,0,28,3585151441606374029169398⟩])))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,5,1,45,45⟩ [⟨1,4,21,3575704402234676846695160⟩,⟨0,0,24,3585151441606374029169401⟩])
 (.pop 42
 (.choose ⟨0,1,1,28,28⟩ [⟨3,5,19,3220914565237281886212858⟩,⟨1,3,22,3221526916024674860831480⟩,⟨0,0,28,3608769040040980795650811⟩])
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,3608767886838276962620082⟩]))))
 (.cut 2 80
 (.cut 1 33
 (.pay (.excess 30
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,3622939599099010441274109⟩])
 (.pop 43
 (.choose ⟨0,5,2,40,40⟩ [⟨3,4,23,3410433107369945142911741⟩,⟨0,0,25,3637110158156764336362240⟩])
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,3637110157593814382936655⟩,⟨0,0,36,3637110157593814382936265⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,3637110158156764336362240⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨2,4,19,3405056874797995301815043⟩,⟨1,1,26,3405714200496151771222784⟩])))
 (.cut 0 23
 (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,2933452⟩]))
 (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,825693386308745961934⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,19,831459401000538878667⟩,⟨2,2,22,831459401206663754442⟩,⟨1,1,33,831459401206663750405⟩])))
 (.cut 2 79
 (.pay (.excess 38
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,19,807261841952531821312⟩,⟨2,4,22,866055490662923514449⟩,⟨1,2,25,866061683249833325296⟩,⟨0,1,32,893731799360397640454⟩,⟨0,0,36,893731799360397640456⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,20,866060838687481017088⟩,⟨3,4,23,866055490662923514449⟩,⟨2,3,26,893731799360397652720⟩,⟨1,2,29,893731799360397640457⟩,⟨1,1,33,893731799360397640454⟩,⟨0,0,36,899498095733292073738⟩])))
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,899498095733241742090⟩])))))))
 (.cut 0 33
 (.pay (.excess 38
 (.choose ⟨0,5,1,45,45⟩ [⟨1,4,21,866055490181836817088⟩,⟨0,0,24,893732362447756202765⟩])
 (.choose ⟨0,1,4,25,23⟩ [⟨2,4,18,786422560095694995918⟩,⟨1,1,26,893732362447756378893⟩])))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,3660696621231049314054926⟩,⟨0,0,32,3660696621231049314054927⟩])
 (.pop 43
 (.choose ⟨0,2,5,25,25⟩ [⟨1,1,19,3660696629393823638729451⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,20,3660734667641113707253961⟩,⟨2,3,26,3660734676086256529629966⟩,⟨1,1,29,3660734667640701340005136⟩,⟨0,0,36,3660734667923550941278993⟩]))))
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,907538147517676851986⟩,⟨0,0,32,907571361564928709396⟩])))))))

private theorem proofrrlrrrrllrr : startrrlrrrrllrr.Covers :=
  Guide.covers (g := trialrrlrrrrllrr) Level1.valid (by decide +kernel)

private theorem proofrrlrrrrllr : startrrlrrrrllr.Covers :=
  Guide.join 3 22 proofrrlrrrrllrl proofrrlrrrrllrr (by decide +kernel)

private theorem proofrrlrrrrll : startrrlrrrrll.Covers :=
  Guide.join 3 6 proofrrlrrrrlll proofrrlrrrrllr (by decide +kernel)

private def startrrlrrrrlr : Start := ⟨23,44,26,40,94,118,6,38⟩

private def trialrrlrrrrlr : Guide :=
  (.cut 1 31
 (.pay (.excess 26
 (.choose ⟨0,1,4,29,29⟩ [⟨1,5,17,1068145097881829763990294⟩,⟨0,0,21,3741027591245653578105623⟩])
 (.pop 33
 (.choose ⟨0,1,5,25,25⟩ [⟨2,5,18,886660303451793146649⟩,⟨1,1,21,913336814269294019352⟩])
 (.pop 42
 (.choose ⟨0,3,2,34,34⟩ [⟨1,3,20,3608801329726678220501783⟩,⟨0,0,28,3660696629395816872768235⟩])
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,3660734667642625854632730⟩])))))
 (.cut 1 33
 (.pay (.pop 23
 (.excess 30
 (.choose ⟨0,1,3,29,29⟩ [⟨1,5,17,3244824⟩,⟨0,0,21,3244813⟩])
 (.choose ⟨0,1,4,25,25⟩ [⟨2,5,18,3244824⟩,⟨1,1,22,3244813⟩]))
 (.choose ⟨0,1,0,30,30⟩ [⟨0,3,20,3759921669987538664780571⟩,⟨0,0,28,3759866316244518654014237⟩])))
 (.cut 3 16
 (.pay (.excess 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,3769368709362123337105408⟩,⟨0,0,20,3774092229047972565876736⟩])
 (.pop 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,262930334196581793792⟩,⟨0,0,20,838378621077513306112⟩])
 (.pop 42
 (.choose ⟨0,1,0,29,28⟩ [⟨0,0,24,3561533856414561880441632⟩])
 (.excess 38
 (.choose ⟨0,1,4,26,22⟩ [⟨3,5,19,3566306950599003859956507⟩,⟨2,2,22,3660755433459376431694571⟩,⟨0,0,36,3660734675805812647133986⟩])
 (.choose ⟨0,1,5,25,20⟩ [⟨3,5,19,3434087606607681435054883⟩,⟨2,2,22,3561591501926636916441835⟩]))))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,4,29,29⟩ [⟨0,0,17,3807156866849879813677861⟩])
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,18,3660763505880920812053285⟩])))
 (.cut 0 33
 (.pay (.excess 38
 (.choose ⟨0,1,4,29,29⟩ [⟨0,0,17,893732364578681152269⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,18,893732364578681152269⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,2,28,28⟩ [⟨1,3,18,929481656945771438886⟩,⟨0,0,28,893734053428541416231⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨2,4,18,893741090302959182630⟩,⟨1,1,26,893734053428541416231⟩]))))))))

private theorem proofrrlrrrrlr : startrrlrrrrlr.Covers :=
  Guide.covers (g := trialrrlrrrrlr) Level1.valid (by decide +kernel)

private theorem proofrrlrrrrl : startrrlrrrrl.Covers :=
  Guide.join 2 93 proofrrlrrrrll proofrrlrrrrlr (by decide +kernel)

private def startrrlrrrrr : Start := ⟨23,44,41,54,68,118,6,38⟩

private def startrrlrrrrrl : Start := ⟨23,36,41,54,68,93,9,36⟩

private def startrrlrrrrrll : Start := ⟨23,36,41,54,68,93,9,22⟩

private def startrrlrrrrrlll : Start := ⟨23,23,41,54,68,93,9,22⟩

private def trialrrlrrrrrlll : Guide :=
  (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,2793472⟩]))

private theorem proofrrlrrrrrlll : startrrlrrrrrlll.Covers :=
  Guide.covers (g := trialrrlrrrrrlll) Level1.valid (by decide +kernel)

private def startrrlrrrrrllr : Start := ⟨24,36,41,54,68,93,9,22⟩

private def startrrlrrrrrllrl : Start := ⟨24,36,41,53,68,80,9,22⟩

private def trialrrlrrrrrllrl : Guide :=
  (.cut 0 24
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,12099325952⟩,⟨0,0,20,12015419392⟩]))
 (.cut 1 46
 (.cut 3 15
 (.cut 0 33
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,786356658116562518016⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3825205248⟩])
 (.pop 32
 (.choose ⟨0,1,2,27,23⟩ [⟨4,5,20,202993086541669160⟩,⟨3,3,24,202993017872515717⟩,⟨0,0,32,207217410870231841⟩])
 (.excess 44
 (.choose ⟨0,2,1,29,28⟩ [⟨2,2,30,838378621421197869865⟩,⟨0,0,32,848757448237483442796⟩])
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,848757448237483442796⟩]))))))
 (.cut 3 13
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,869529175756261974750⟩])
 (.pop 35
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,869529175756261974826⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,5,19,468287159542379197227⟩,⟨3,3,23,468297573429322724054⟩]))))
 (.cut 0 35
 (.pay (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,869529175756261974826⟩]))
 (.pay (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,869529175756261991200⟩])))))
 (.cut 2 74
 (.cut 0 30
 (.cut 3 21
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,8992587776⟩,⟨0,0,20,12079595520⟩])
 (.choose ⟨0,1,1,27,26⟩ [⟨5,5,21,13290713802⟩,⟨4,4,24,13290709458⟩,⟨3,3,27,13357740844⟩,⟨0,0,30,13525525128⟩])))
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,12921380864⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,12098433024⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,7751073792⟩])))))
 (.cut 0 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,937554078280114503680⟩,⟨0,0,20,938707281331269664768⟩]))
 (.cut 3 20
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,869515102007426441950⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,870679845873204179739⟩,⟨1,1,24,869515102007426441950⟩,⟨0,0,36,869515102007426442031⟩])))
 (.pay (.excess 40
 (.choose ⟨0,3,2,31,31⟩ [⟨5,5,21,929481656945771438886⟩,⟨1,2,24,893734053428541416201⟩,⟨0,0,32,899498379476598940426⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,21,893741090302959182630⟩,⟨1,1,30,869515102007426441994⟩,⟨0,0,36,869515102007426442032⟩]))))))
 (.cut 0 33
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,825693365143145865216⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,12014546944⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,942166890471330152448⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,869515102007426441994⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,893741090302959182630⟩,⟨2,2,23,869522701831797629746⟩]))))))
 (.cut 3 10
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,13740539904⟩,⟨0,0,20,6811549696⟩]))
 (.cut 2 74
 (.cut 1 49
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,12921380864⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,13643206656⟩,⟨0,0,20,13710331904⟩])
 (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,5083496448⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,13639876608⟩,⟨0,0,20,13706985472⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,20,12921533236⟩,⟨3,4,23,13357740853⟩,⟨1,1,26,13525525302⟩]))))))
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,13807648768⟩]))
 (.pay (.excess 48
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,13005430784⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,13710331904⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,12650020864⟩]))))))
 (.cut 3 20
 (.pay (.excess 50
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,13824425984⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,20,13827515104⟩])))
 (.pay (.excess 48
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,13005430784⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,13710331904⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,12650020864⟩])))))))))

private theorem proofrrlrrrrrllrl : startrrlrrrrrllrl.Covers :=
  Guide.covers (g := trialrrlrrrrrllrl) Level1.valid (by decide +kernel)

private def startrrlrrrrrllrr : Start := ⟨24,36,41,53,81,93,9,22⟩

private def trialrrlrrrrrllrr : Guide :=
  (.cut 0 26
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,13708877824⟩,⟨0,0,20,12602765312⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,13710331904⟩,⟨0,0,20,8559759360⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,13706985472⟩,⟨0,0,20,13857980416⟩]))))
 (.cut 3 9
 (.pay (.pop 35
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,949086109041663410176⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,949087797685868560384⟩])))
 (.cut 3 11
 (.pay (.pop 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,952545717706073047040⟩])
 (.excess 46
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,949079916798471741440⟩])
 (.pop 35
 (.choose ⟨0,1,5,25,12⟩ [⟨4,4,20,952544873761779917610⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,949079916247508054016⟩])))))
 (.cut 0 32
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,232555105650475008⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,19,232555106576311104⟩])))
 (.cut 3 21
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,961771057181144121344⟩]))
 (.cut 1 43
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,869515102007423139840⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,952545717911828824064⟩]))))))))

private theorem proofrrlrrrrrllrr : startrrlrrrrrllrr.Covers :=
  Guide.covers (g := trialrrlrrrrrllrr) Level1.valid (by decide +kernel)

private theorem proofrrlrrrrrllr : startrrlrrrrrllr.Covers :=
  Guide.join 2 80 proofrrlrrrrrllrl proofrrlrrrrrllrr (by decide +kernel)

private theorem proofrrlrrrrrll : startrrlrrrrrll.Covers :=
  Guide.join 0 23 proofrrlrrrrrlll proofrrlrrrrrllr (by decide +kernel)

private def startrrlrrrrrlr : Start := ⟨23,36,41,54,68,93,23,36⟩

private def startrrlrrrrrlrl : Start := ⟨23,23,41,54,68,93,23,36⟩

private def trialrrlrrrrrlrl : Guide :=
  (.pay (.choose ⟨0,5,1,45,45⟩ [⟨0,0,21,2793982⟩]))

private theorem proofrrlrrrrrlrl : startrrlrrrrrlrl.Covers :=
  Guide.covers (g := trialrrlrrrrrlrl) Level1.valid (by decide +kernel)

private def startrrlrrrrrlrr : Start := ⟨24,36,41,54,68,93,23,36⟩

private def startrrlrrrrrlrrl : Start := ⟨24,36,41,53,68,80,23,36⟩

private def trialrrlrrrrrlrrl : Guide :=
  (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,929481656945771438886⟩])
 (.choose ⟨0,2,3,27,27⟩ [⟨3,5,19,866055492106368152387⟩,⟨2,3,23,893741090302959182630⟩,⟨1,2,29,893732364578681152324⟩,⟨0,0,33,966384152292445283141⟩])))
 (.cut 1 47
 (.cut 2 74
 (.cut 3 29
 (.cut 0 29
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,3,1,34,34⟩ [⟨4,4,24,13525738307⟩,⟨0,0,25,13525738311⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,19,13290709458⟩,⟨2,2,26,13525738311⟩,⟨1,1,33,13525738141⟩])))
 (.pay (.excess 44
 (.choose ⟨0,3,1,34,34⟩ [⟨1,3,24,13525738312⟩,⟨0,0,28,13525635744⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,19,13525738311⟩,⟨2,2,26,13525738141⟩]))))
 (.cut 0 34
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,970996966409802896201⟩,⟨0,0,32,972150169389386453833⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,21,831483329054189564710⟩,⟨4,4,24,831474603329911538500⟩,⟨3,3,27,831427034058847437644⟩,⟨1,1,30,974456575348553569097⟩,⟨0,0,36,974456575348553569102⟩])))
 (.pay (.choose ⟨0,2,1,29,29⟩ [⟨1,2,27,974454886567932904261⟩,⟨0,0,32,974407880246822224688⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,977916184287304241999⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,29,980222590246471357265⟩,⟨0,1,32,982528996205638472531⟩,⟨0,0,36,982528996205638472533⟩]))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,893732364578681152324⟩,⟨0,0,28,966384154491468538693⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,19,893741090302959182630⟩,⟨2,3,22,698888630300124013398⟩,⟨1,1,30,974454605023716467525⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,2,28,28⟩ [⟨1,3,18,831459403681169040215⟩,⟨0,2,28,974456575829589779288⟩,⟨0,0,32,977916184974498882393⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,19,831459403681169040215⟩,⟨2,3,26,831459405880192295768⟩,⟨1,1,30,974456575829589676890⟩])))))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,13525635744⟩,⟨0,2,28,13525635930⟩,⟨0,0,32,13525635931⟩])
 (.pop 25
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,20,13525738327⟩,⟨3,4,23,14062740312⟩,⟨2,3,26,14180209498⟩,⟨1,1,30,14264116060⟩,⟨0,0,36,14297678685⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,20,13525939031⟩,⟨3,4,23,13525943128⟩,⟨2,3,26,13525951322⟩,⟨1,1,30,13525951326⟩,⟨0,0,36,13089747807⟩]))))
 (.cut 2 75
 (.pay (.excess 46
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,14062740320⟩,⟨0,0,28,14264066913⟩])
 (.excess 50
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,14062740119⟩,⟨3,4,23,14062740314⟩,⟨2,3,26,14230512480⟩,⟨2,2,30,14297621345⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,20,14062740119⟩,⟨3,4,23,14062740126⟩,⟨3,3,27,14264066913⟩,⟨2,2,30,14296883873⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,14264066913⟩])
 (.excess 50
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,14062740314⟩,⟨2,2,23,14264066913⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,20,14062740314⟩,⟨3,4,23,14264066913⟩,⟨2,2,26,14296884066⟩,⟨1,1,33,14297744227⟩]))))))))

private theorem proofrrlrrrrrlrrl : startrrlrrrrrlrrl.Covers :=
  Guide.covers (g := trialrrlrrrrrlrrl) Level1.valid (by decide +kernel)

private def startrrlrrrrrlrrr : Start := ⟨24,36,41,53,81,93,23,36⟩

private def trialrrlrrrrrlrrr : Guide :=
  (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,3,28,28⟩ [⟨1,3,17,929481656945771438886⟩,⟨0,2,28,893732364578681152357⟩,⟨0,0,32,893732364578681152241⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨2,3,19,893741090302959182630⟩,⟨1,2,29,893732364578681152357⟩,⟨1,1,33,907570800333683843825⟩])))
 (.cut 1 47
 (.cut 2 87
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,2,28,28⟩ [⟨1,4,18,929481656945771438886⟩,⟨0,0,25,893732364578681152358⟩])
 (.pop 34
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,20,893741090302959182630⟩,⟨2,3,26,966384154491468538726⟩,⟨1,2,29,899498379476598940519⟩,⟨0,1,32,1006746256577869800296⟩,⟨0,0,36,1009052662537036915562⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,20,893741090302959182630⟩,⟨2,3,26,966393163890820539238⟩,⟨1,2,29,899523998167336383340⟩,⟨1,1,33,1006745979639486120724⟩,⟨0,0,36,1009052385736125752173⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,1,2,28,28⟩ [⟨2,5,18,831474603329911415565⟩,⟨1,3,21,966384154491468538734⟩,⟨0,2,28,977916184974498882393⟩,⟨0,0,32,786436073781416059759⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,19,831459403681169040240⟩,⟨2,3,26,972150169732983710577⟩,⟨1,1,30,1006746261182074639218⟩]))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,893732364578681152241⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,19,893741090302959182630⟩,⟨2,4,22,899498379476598940518⟩,⟨2,3,26,1018247887076220625766⟩,⟨1,1,29,1018251264775941153652⟩])))
 (.cut 2 92
 (.pay (.excess 42
 (.choose ⟨0,1,3,28,28⟩ [⟨1,5,17,966384154491468538734⟩,⟨1,3,21,786436073781416059765⟩,⟨0,0,28,786436079072815768431⟩])
 (.pop 24
 (.excess 44
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,19,14062740334⟩,⟨2,2,22,14817899381⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,20,13525738252⟩,⟨2,3,26,14817899378⟩,⟨1,2,29,14817899382⟩,⟨0,0,32,14817899357⟩]))
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,20,786512072025128199031⟩,⟨2,3,26,786436079072816092018⟩,⟨0,0,29,786436079072816087928⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,1,3,28,28⟩ [⟨1,4,17,899498379476598940537⟩,⟨0,0,25,786436079072815768431⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,19,786541069239128843129⟩,⟨2,4,22,1006746261869269508968⟩,⟨1,1,26,786436079072815666042⟩]))))))
 (.cut 1 49
 (.pay (.excess 42
 (.choose ⟨0,1,3,28,28⟩ [⟨1,5,17,13525738361⟩,⟨1,3,21,13525738357⟩,⟨0,0,28,13525738351⟩])
 (.pop 24
 (.excess 44
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,19,13525738357⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,20,14817899385⟩,⟨3,4,23,14817899369⟩,⟨2,3,26,14817899387⟩,⟨0,0,29,14817866620⟩]))
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,20,13526078329⟩,⟨3,4,23,13526078312⟩,⟨2,3,26,13526061949⟩,⟨1,2,29,13526082424⟩,⟨0,0,32,13005943678⟩]))))
 (.cut 2 90
 (.pay (.excess 46
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,13525660543⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,19,14264066913⟩,⟨3,4,23,14297621376⟩,⟨2,2,26,13207348097⟩,⟨1,1,33,13207225219⟩])))
 (.pay (.excess 48
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,13207348097⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,19,14297412480⟩,⟨2,2,23,13207348097⟩])))))))

private theorem proofrrlrrrrrlrrr : startrrlrrrrrlrrr.Covers :=
  Guide.covers (g := trialrrlrrrrrlrrr) Level1.valid (by decide +kernel)

private theorem proofrrlrrrrrlrr : startrrlrrrrrlrr.Covers :=
  Guide.join 2 80 proofrrlrrrrrlrrl proofrrlrrrrrlrrr (by decide +kernel)

private theorem proofrrlrrrrrlr : startrrlrrrrrlr.Covers :=
  Guide.join 0 23 proofrrlrrrrrlrl proofrrlrrrrrlrr (by decide +kernel)

private theorem proofrrlrrrrrl : startrrlrrrrrl.Covers :=
  Guide.join 3 22 proofrrlrrrrrll proofrrlrrrrrlr (by decide +kernel)

private def startrrlrrrrrr : Start := ⟨23,36,41,54,94,118,9,36⟩

private def trialrrlrrrrrr : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1039035946467413983232⟩]))
 (.cut 0 23
 (.pay (.choose ⟨0,1,3,29,29⟩ [⟨0,0,17,2794374⟩]))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,929481656945771438886⟩])
 (.pop 35
 (.choose ⟨0,1,5,25,23⟩ [⟨2,3,18,893741090302959182630⟩,⟨1,1,29,893732364578681152391⟩])
 (.excess 38
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,18,929481656945771438886⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨2,3,18,893741090302959182630⟩,⟨1,1,29,893768400043117146919⟩])))))
 (.cut 3 21
 (.pay (.pop 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1039035946811098955776⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1039035946811078475776⟩])))
 (.cut 2 106
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,5,28,28⟩ [⟨1,3,17,929481656945771438886⟩,⟨0,0,28,893732364578681152391⟩])
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,19,893741090302959182630⟩,⟨2,4,22,1018247887076220625802⟩,⟨1,2,25,907570800333683843956⟩,⟨0,0,32,1047108360863294317451⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,30,30⟩ [⟨0,3,20,1018278291665105085325⟩,⟨0,0,28,1050567969802044990350⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,19,1050567975093444699021⟩,⟨1,2,29,1050567969802044990352⟩,⟨0,0,33,1050567976811431515025⟩])))
 (.cut 3 22
 (.pay (.excess 48
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,62616448737280⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,15285796864⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,62616093327360⟩]))))
 (.cut 1 49
 (.cut 2 100
 (.pay (.excess 44
 (.choose ⟨0,1,1,29,29⟩ [⟨2,5,18,62616969044877⟩,⟨1,4,21,62616969044847⟩,⟨0,3,24,62616968942482⟩,⟨0,0,28,62616968942483⟩])
 (.choose ⟨0,3,2,34,34⟩ [⟨4,5,20,62616969044877⟩,⟨2,4,22,62616968942458⟩,⟨1,3,25,62616969499540⟩,⟨0,2,28,62616449414038⟩,⟨0,0,32,62616449414040⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,30,30⟩ [⟨0,4,20,62616968942482⟩,⟨0,0,24,62616969507731⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,19,62616969044842⟩,⟨2,4,22,62616969499540⟩,⟨1,1,26,62616969507729⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,30,30⟩ [⟨0,4,20,15237469076⟩,⟨0,0,24,15237477265⟩])
 (.excess 50
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,19,13526193044⟩,⟨2,2,22,15237477273⟩])
 (.pop 25
 (.choose ⟨0,1,4,25,21⟩ [⟨3,5,19,15287800724⟩,⟨2,2,23,15287808922⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,19,13526193044⟩,⟨2,4,22,15237485467⟩,⟨2,2,26,15237485464⟩])))))))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,893732364578681152391⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨2,5,18,1065517668765101351815⟩,⟨2,4,22,1066670590269708198791⟩,⟨1,1,26,1069019217475381912478⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,1069019225790438597536⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨2,5,18,1050571637085640483726⟩,⟨2,4,22,1050572481716729045920⟩,⟨1,1,26,1050567978117101675425⟩])))
 (.cut 2 117
 (.pay (.excess 44
 (.choose ⟨0,1,0,30,30⟩ [⟨0,4,20,63716481135507⟩,⟨0,0,24,63716481127329⟩])
 (.excess 48
 (.choose ⟨0,1,4,25,23⟩ [⟨2,5,18,63716481127330⟩,⟨2,4,22,63716481135507⟩,⟨1,1,26,63716481127320⟩])
 (.pop 27
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,19,15556236185⟩,⟨2,4,22,15556244387⟩,⟨2,2,26,15556297624⟩])
 (.pop 28
 (.excess 50
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,19,13526246306⟩,⟨1,1,22,13006168997⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,19,13526246311⟩,⟨2,2,22,13006168997⟩]))
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,19,63716481180584⟩,⟨1,1,22,62619200955305⟩]))))))
 (.pay (.excess 48
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,62619200963480⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨2,2,19,62619200963480⟩,⟨1,1,33,62619200963501⟩])))))))))))

private theorem proofrrlrrrrrr : startrrlrrrrrr.Covers :=
  Guide.covers (g := trialrrlrrrrrr) Level1.valid (by decide +kernel)

private theorem proofrrlrrrrr : startrrlrrrrr.Covers :=
  Guide.join 2 93 proofrrlrrrrrl proofrrlrrrrrr (by decide +kernel)

private theorem proofrrlrrrr : startrrlrrrr.Covers :=
  Guide.join 1 40 proofrrlrrrrl proofrrlrrrrr (by decide +kernel)

private theorem proofrrlrrr : startrrlrrr.Covers :=
  Guide.join 0 22 proofrrlrrrl proofrrlrrrr (by decide +kernel)

private theorem proofrrlrr : startrrlrr.Covers :=
  Guide.join 1 25 proofrrlrrl proofrrlrrr (by decide +kernel)

private theorem proofrrlr : startrrlr.Covers :=
  Guide.join 1 17 proofrrlrl proofrrlrr (by decide +kernel)

private theorem proofrrl : startrrl.Covers :=
  Guide.join 2 67 proofrrll proofrrlr (by decide +kernel)

private def startrrr : Start := ⟨21,44,8,56,119,220,3,38⟩

private def trialrrr : Guide :=
  (.cut 1 25
 (.pay (.pop 24
 (.choose ⟨0,1,4,29,29⟩ [⟨0,0,17,3248918⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,4449555544116771469037568⟩])))
 (.cut 1 37
 (.pay (.excess 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,4449555544134707253534720⟩])
 (.pop 43
 (.choose ⟨0,1,5,29,29⟩ [⟨0,0,17,4303005347551192561115941⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,3807156866849879810375680⟩]))))
 (.cut 1 39
 (.pay (.excess 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1086317271501462233088⟩])
 (.excess 36
 (.choose ⟨0,1,5,29,29⟩ [⟨0,0,17,929481656945771438886⟩])
 (.choose ⟨0,1,5,26,26⟩ [⟨1,1,17,929481656945771438886⟩,⟨0,0,36,1082857653230384604079⟩]))))
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1089776880593485692928⟩]))
 (.cut 2 152
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,5,30,30⟩ [⟨1,5,17,1082857662370075009970⟩,⟨0,4,20,1082857662370075009971⟩,⟨0,0,24,1082857662370075009967⟩])
 (.pop 34
 (.choose ⟨0,1,4,25,25⟩ [⟨2,5,18,1050575860241083294643⟩,⟨1,1,22,1094389692165910586292⟩])
 (.choose ⟨0,3,1,37,37⟩ [⟨4,5,20,1082859914722010674099⟩,⟨0,0,21,1097842827729953321910⟩]))))
 (.pay (.excess 48
 (.choose ⟨0,1,5,30,30⟩ [⟨0,0,17,65436699509684⟩])
 (.pop 27
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,18,15975809972⟩])
 (.pop 28
 (.excess 50
 (.choose ⟨0,1,4,25,23⟩ [⟨1,1,18,15975793588⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,18,15975793588⟩]))
 (.choose ⟨0,1,5,25,22⟩ [⟨1,1,18,65436699542457⟩]))))))
 (.pay (.choose ⟨0,1,4,30,30⟩ [⟨0,0,17,1101308910043412493242⟩])))))))

private theorem proofrrr : startrrr.Covers :=
  Guide.covers (g := trialrrr) Level1.valid (by decide +kernel)

private theorem proofrr : startrr.Covers :=
  Guide.join 2 118 proofrrl proofrrr (by decide +kernel)

private theorem proofr : startr.Covers :=
  Guide.join 2 15 proofrl proofrr (by decide +kernel)

theorem all_covered : firstStart.Covers :=
  Guide.join 2 11 proofl proofr (by decide +kernel)

#print axioms all_covered
end Erdos151.Order67.G11Core.Flow
