import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p3_4 : pGoal base e3 e4 :=
  pIndexed_sound base (p:=[v4, v7, v2, v3, v10, v14, v18, v16, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v15, v12, v13, v9, v0, v1, v6, v8, v5])
    (q:=[e6, e10, e2, e40, e13, e19, e22, e21, e24, e30, e33, e35, e32, e29, e28, e31, e37, e14, e17, e15, e12, e39, e0, e9, e5, e7]) (by decide)

theorem p3_5 : pGoal base e3 e5 :=
  pIndexed_sound base (p:=[v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2, v7, v5, v0, v1, v6])
    (q:=[e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2, e10, e4, e8, e0, e9]) (by decide)

theorem p3_6 : pGoal base e3 e6 :=
  pIndexed_sound base (p:=[v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v8, v5, v0, v1, v2, v7])
    (q:=[e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e11, e7, e8, e0, e1, e10]) (by decide)

theorem p3_7 : pGoal base e3 e7 :=
  pIndexed_sound base (p:=[v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2, v7, v5, v0, v1, v6, v8])
    (q:=[e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2, e10, e4, e8, e0, e9, e5]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
