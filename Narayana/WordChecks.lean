module

public import Narayana.Words.R001
public import Narayana.Words.R002
public import Narayana.Words.R003
public import Narayana.Words.R004
public import Narayana.Words.R005
public import Narayana.Words.R006
public import Narayana.Words.R007
public import Narayana.Words.R008
public import Narayana.Words.R009
public import Narayana.Words.R010
public import Narayana.Words.R011
public import Narayana.Words.R012
public import Narayana.Words.R013
public import Narayana.Words.R014
public import Narayana.Words.R015
public import Narayana.Words.R016
public import Narayana.Words.R017
public import Narayana.Words.R018
public import Narayana.Words.R019
public import Narayana.Words.R020
public import Narayana.Words.R021
public import Narayana.Words.R022
public import Narayana.Words.R023
public import Narayana.Words.R024
public import Narayana.Words.R025
public import Narayana.Words.R026
public import Narayana.Words.R027
public import Narayana.Words.R028
public import Narayana.Words.R029
public import Narayana.Words.R030
public import Narayana.Words.R031
public import Narayana.Words.R032
public import Narayana.Words.R033
public import Narayana.Words.R034
public import Narayana.Words.R035
public import Narayana.Words.R036
public import Narayana.Words.R037
public import Narayana.Words.R038
public import Narayana.Words.R039
public import Narayana.Words.R040
public import Narayana.Words.R041
public import Narayana.Words.R042
public import Narayana.Words.R043
public import Narayana.Words.R044
public import Narayana.Words.R045
public import Narayana.Words.R046
public import Narayana.Words.R047
public import Narayana.Words.R048
public import Narayana.Words.R049
public import Narayana.Words.R050
public import Narayana.Words.R051
public import Narayana.Words.R052
public import Narayana.Words.R053
public import Narayana.Words.R054
public import Narayana.Words.R055
public import Narayana.Words.R056
public import Narayana.Words.R057
public import Narayana.Words.R058
public import Narayana.Words.R059
public import Narayana.Words.R060
public import Narayana.Words.R061
public import Narayana.Words.R062
public import Narayana.Words.R063
public import Narayana.Words.R064
public import Narayana.Words.R065
public import Narayana.Words.R066
public import Narayana.Words.R067
public import Narayana.Words.R068
public import Narayana.Words.R069
public import Narayana.Words.R070
public import Narayana.Words.R071
public import Narayana.Words.R072
public import Narayana.Words.R073
public import Narayana.Words.R074
public import Narayana.Words.R075
public import Narayana.Words.R076
public import Narayana.Words.R077
public import Narayana.Words.R078
public import Narayana.Words.R079
public import Narayana.Words.R080
public import Narayana.Words.R081
public import Narayana.Words.R082
public import Narayana.Words.R083
public import Narayana.Words.R084
public import Narayana.Words.R085
public import Narayana.Words.R086
public import Narayana.Words.R087
public import Narayana.Words.R088
public import Narayana.Words.R089
public import Narayana.Words.R090
public import Narayana.Words.R091
public import Narayana.Words.R092
public import Narayana.Words.R093
public import Narayana.Words.R094
public import Narayana.Words.R095
public import Narayana.Words.R096
public import Narayana.Words.R097
public import Narayana.Words.R098
public import Narayana.Words.R099
public import Narayana.Words.R100
public import Narayana.Words.R101
public import Narayana.Words.R102
public import Narayana.Words.R103
public import Narayana.Words.R104
public import Narayana.Words.R105
public import Narayana.Words.R106
public import Narayana.Words.R107

@[expose] public section

/-! Concatenate the consecutive certified rectangles. -/
namespace Narayana.Word

private theorem span2_3 : series 2 2 = true :=
  series_join (r := 1) (s := 1) checked2 checked3

private theorem span1_3 : series 1 3 = true :=
  series_join (r := 1) (s := 2) checked1 span2_3

private theorem span5_6 : series 5 2 = true :=
  series_join (r := 1) (s := 1) checked5 checked6

private theorem span4_6 : series 4 3 = true :=
  series_join (r := 1) (s := 2) checked4 span5_6

private theorem span1_6 : series 1 6 = true :=
  series_join (r := 3) (s := 3) span1_3 span4_6

private theorem span8_9 : series 8 2 = true :=
  series_join (r := 1) (s := 1) checked8 checked9

private theorem span7_9 : series 7 3 = true :=
  series_join (r := 1) (s := 2) checked7 span8_9

private theorem span10_11 : series 10 2 = true :=
  series_join (r := 1) (s := 1) checked10 checked11

private theorem span12_13 : series 12 2 = true :=
  series_join (r := 1) (s := 1) checked12 checked13

private theorem span10_13 : series 10 4 = true :=
  series_join (r := 2) (s := 2) span10_11 span12_13

private theorem span7_13 : series 7 7 = true :=
  series_join (r := 3) (s := 4) span7_9 span10_13

private theorem span1_13 : series 1 13 = true :=
  series_join (r := 6) (s := 7) span1_6 span7_13

private theorem span15_16 : series 15 2 = true :=
  series_join (r := 1) (s := 1) checked15 checked16

private theorem span14_16 : series 14 3 = true :=
  series_join (r := 1) (s := 2) checked14 span15_16

private theorem span18_19 : series 18 2 = true :=
  series_join (r := 1) (s := 1) checked18 checked19

private theorem span17_19 : series 17 3 = true :=
  series_join (r := 1) (s := 2) checked17 span18_19

private theorem span14_19 : series 14 6 = true :=
  series_join (r := 3) (s := 3) span14_16 span17_19

private theorem span21_22 : series 21 2 = true :=
  series_join (r := 1) (s := 1) checked21 checked22

private theorem span20_22 : series 20 3 = true :=
  series_join (r := 1) (s := 2) checked20 span21_22

private theorem span23_24 : series 23 2 = true :=
  series_join (r := 1) (s := 1) checked23 checked24

private theorem span25_26 : series 25 2 = true :=
  series_join (r := 1) (s := 1) checked25 checked26

private theorem span23_26 : series 23 4 = true :=
  series_join (r := 2) (s := 2) span23_24 span25_26

private theorem span20_26 : series 20 7 = true :=
  series_join (r := 3) (s := 4) span20_22 span23_26

private theorem span14_26 : series 14 13 = true :=
  series_join (r := 6) (s := 7) span14_19 span20_26

private theorem span1_26 : series 1 26 = true :=
  series_join (r := 13) (s := 13) span1_13 span14_26

private theorem span28_29 : series 28 2 = true :=
  series_join (r := 1) (s := 1) checked28 checked29

private theorem span27_29 : series 27 3 = true :=
  series_join (r := 1) (s := 2) checked27 span28_29

private theorem span31_32 : series 31 2 = true :=
  series_join (r := 1) (s := 1) checked31 checked32

private theorem span30_32 : series 30 3 = true :=
  series_join (r := 1) (s := 2) checked30 span31_32

private theorem span27_32 : series 27 6 = true :=
  series_join (r := 3) (s := 3) span27_29 span30_32

private theorem span34_35 : series 34 2 = true :=
  series_join (r := 1) (s := 1) checked34 checked35

private theorem span33_35 : series 33 3 = true :=
  series_join (r := 1) (s := 2) checked33 span34_35

private theorem span36_37 : series 36 2 = true :=
  series_join (r := 1) (s := 1) checked36 checked37

private theorem span38_39 : series 38 2 = true :=
  series_join (r := 1) (s := 1) checked38 checked39

private theorem span36_39 : series 36 4 = true :=
  series_join (r := 2) (s := 2) span36_37 span38_39

private theorem span33_39 : series 33 7 = true :=
  series_join (r := 3) (s := 4) span33_35 span36_39

private theorem span27_39 : series 27 13 = true :=
  series_join (r := 6) (s := 7) span27_32 span33_39

private theorem span41_42 : series 41 2 = true :=
  series_join (r := 1) (s := 1) checked41 checked42

private theorem span40_42 : series 40 3 = true :=
  series_join (r := 1) (s := 2) checked40 span41_42

private theorem span43_44 : series 43 2 = true :=
  series_join (r := 1) (s := 1) checked43 checked44

private theorem span45_46 : series 45 2 = true :=
  series_join (r := 1) (s := 1) checked45 checked46

private theorem span43_46 : series 43 4 = true :=
  series_join (r := 2) (s := 2) span43_44 span45_46

private theorem span40_46 : series 40 7 = true :=
  series_join (r := 3) (s := 4) span40_42 span43_46

private theorem span48_49 : series 48 2 = true :=
  series_join (r := 1) (s := 1) checked48 checked49

private theorem span47_49 : series 47 3 = true :=
  series_join (r := 1) (s := 2) checked47 span48_49

private theorem span50_51 : series 50 2 = true :=
  series_join (r := 1) (s := 1) checked50 checked51

private theorem span52_53 : series 52 2 = true :=
  series_join (r := 1) (s := 1) checked52 checked53

private theorem span50_53 : series 50 4 = true :=
  series_join (r := 2) (s := 2) span50_51 span52_53

private theorem span47_53 : series 47 7 = true :=
  series_join (r := 3) (s := 4) span47_49 span50_53

private theorem span40_53 : series 40 14 = true :=
  series_join (r := 7) (s := 7) span40_46 span47_53

private theorem span27_53 : series 27 27 = true :=
  series_join (r := 13) (s := 14) span27_39 span40_53

private theorem span1_53 : series 1 53 = true :=
  series_join (r := 26) (s := 27) span1_26 span27_53

private theorem span55_56 : series 55 2 = true :=
  series_join (r := 1) (s := 1) checked55 checked56

private theorem span54_56 : series 54 3 = true :=
  series_join (r := 1) (s := 2) checked54 span55_56

private theorem span58_59 : series 58 2 = true :=
  series_join (r := 1) (s := 1) checked58 checked59

private theorem span57_59 : series 57 3 = true :=
  series_join (r := 1) (s := 2) checked57 span58_59

private theorem span54_59 : series 54 6 = true :=
  series_join (r := 3) (s := 3) span54_56 span57_59

private theorem span61_62 : series 61 2 = true :=
  series_join (r := 1) (s := 1) checked61 checked62

private theorem span60_62 : series 60 3 = true :=
  series_join (r := 1) (s := 2) checked60 span61_62

private theorem span63_64 : series 63 2 = true :=
  series_join (r := 1) (s := 1) checked63 checked64

private theorem span65_66 : series 65 2 = true :=
  series_join (r := 1) (s := 1) checked65 checked66

private theorem span63_66 : series 63 4 = true :=
  series_join (r := 2) (s := 2) span63_64 span65_66

private theorem span60_66 : series 60 7 = true :=
  series_join (r := 3) (s := 4) span60_62 span63_66

private theorem span54_66 : series 54 13 = true :=
  series_join (r := 6) (s := 7) span54_59 span60_66

private theorem span68_69 : series 68 2 = true :=
  series_join (r := 1) (s := 1) checked68 checked69

private theorem span67_69 : series 67 3 = true :=
  series_join (r := 1) (s := 2) checked67 span68_69

private theorem span70_71 : series 70 2 = true :=
  series_join (r := 1) (s := 1) checked70 checked71

private theorem span72_73 : series 72 2 = true :=
  series_join (r := 1) (s := 1) checked72 checked73

private theorem span70_73 : series 70 4 = true :=
  series_join (r := 2) (s := 2) span70_71 span72_73

private theorem span67_73 : series 67 7 = true :=
  series_join (r := 3) (s := 4) span67_69 span70_73

private theorem span75_76 : series 75 2 = true :=
  series_join (r := 1) (s := 1) checked75 checked76

private theorem span74_76 : series 74 3 = true :=
  series_join (r := 1) (s := 2) checked74 span75_76

private theorem span77_78 : series 77 2 = true :=
  series_join (r := 1) (s := 1) checked77 checked78

private theorem span79_80 : series 79 2 = true :=
  series_join (r := 1) (s := 1) checked79 checked80

private theorem span77_80 : series 77 4 = true :=
  series_join (r := 2) (s := 2) span77_78 span79_80

private theorem span74_80 : series 74 7 = true :=
  series_join (r := 3) (s := 4) span74_76 span77_80

private theorem span67_80 : series 67 14 = true :=
  series_join (r := 7) (s := 7) span67_73 span74_80

private theorem span54_80 : series 54 27 = true :=
  series_join (r := 13) (s := 14) span54_66 span67_80

private theorem span82_83 : series 82 2 = true :=
  series_join (r := 1) (s := 1) checked82 checked83

private theorem span81_83 : series 81 3 = true :=
  series_join (r := 1) (s := 2) checked81 span82_83

private theorem span85_86 : series 85 2 = true :=
  series_join (r := 1) (s := 1) checked85 checked86

private theorem span84_86 : series 84 3 = true :=
  series_join (r := 1) (s := 2) checked84 span85_86

private theorem span81_86 : series 81 6 = true :=
  series_join (r := 3) (s := 3) span81_83 span84_86

private theorem span88_89 : series 88 2 = true :=
  series_join (r := 1) (s := 1) checked88 checked89

private theorem span87_89 : series 87 3 = true :=
  series_join (r := 1) (s := 2) checked87 span88_89

private theorem span90_91 : series 90 2 = true :=
  series_join (r := 1) (s := 1) checked90 checked91

private theorem span92_93 : series 92 2 = true :=
  series_join (r := 1) (s := 1) checked92 checked93

private theorem span90_93 : series 90 4 = true :=
  series_join (r := 2) (s := 2) span90_91 span92_93

private theorem span87_93 : series 87 7 = true :=
  series_join (r := 3) (s := 4) span87_89 span90_93

private theorem span81_93 : series 81 13 = true :=
  series_join (r := 6) (s := 7) span81_86 span87_93

private theorem span95_96 : series 95 2 = true :=
  series_join (r := 1) (s := 1) checked95 checked96

private theorem span94_96 : series 94 3 = true :=
  series_join (r := 1) (s := 2) checked94 span95_96

private theorem span97_98 : series 97 2 = true :=
  series_join (r := 1) (s := 1) checked97 checked98

private theorem span99_100 : series 99 2 = true :=
  series_join (r := 1) (s := 1) checked99 checked100

private theorem span97_100 : series 97 4 = true :=
  series_join (r := 2) (s := 2) span97_98 span99_100

private theorem span94_100 : series 94 7 = true :=
  series_join (r := 3) (s := 4) span94_96 span97_100

private theorem span102_103 : series 102 2 = true :=
  series_join (r := 1) (s := 1) checked102 checked103

private theorem span101_103 : series 101 3 = true :=
  series_join (r := 1) (s := 2) checked101 span102_103

private theorem span104_105 : series 104 2 = true :=
  series_join (r := 1) (s := 1) checked104 checked105

private theorem span106_107 : series 106 2 = true :=
  series_join (r := 1) (s := 1) checked106 checked107

private theorem span104_107 : series 104 4 = true :=
  series_join (r := 2) (s := 2) span104_105 span106_107

private theorem span101_107 : series 101 7 = true :=
  series_join (r := 3) (s := 4) span101_103 span104_107

private theorem span94_107 : series 94 14 = true :=
  series_join (r := 7) (s := 7) span94_100 span101_107

private theorem span81_107 : series 81 27 = true :=
  series_join (r := 13) (s := 14) span81_93 span94_107

private theorem span54_107 : series 54 54 = true :=
  series_join (r := 27) (s := 27) span54_80 span81_107

theorem checked : series 1 107 = true :=
  series_join (r := 53) (s := 54) span1_53 span54_107

end Narayana.Word
