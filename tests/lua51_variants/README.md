# Lua 5.1 变体 fixture

全部由本目录的 `sample.lua` 编译，不含任何固件内容。`*_stripped.luac` 使用 `luac -s`，其余保留 debug 信息。从仓库根目录执行 `luac -o tests/lua51_variants/NAME.luac tests/lua51_variants/sample.lua`。

| 文件 | 编译器 |
| --- | --- |
| `stock*.luac` | 官方 Lua 5.1.5 |
| `openwrt*.luac` | Lua 5.1.5 加 [OpenWrt 补丁](https://github.com/openwrt/openwrt/tree/1da2e82c1182a3fd681da5760be96821213afadd/package/utils/lua/patches) 010、011、012、013、015、030、300 |
| `tplink_archer*.luac` | 上一行的编译器，仅将 `lopcodes.h`、`lopcodes.c` 换成 TP-Link [GPL 源码](https://static.tp-link.com/upload/gpl-code/2022/202208/20220829/GPL_AX55v1.tar.gz)中 `ibase/lua/src/src/` 下的同名文件 |
