const fs = require("node:fs"), vm = require("node:vm")
const base = __dirname
const args = process.argv.slice(2)
process.argv[1] = "/bin/lean"
process.cwd = () => "/"
globalThis.Module = {
    arguments: ["--threads=1", ...args],
    locateFile: f => base + "/" + f,
    mainScriptUrlOrBlob: base + "/lean.js",
    preRun: [() => {
        const F = Module.FS
        for (const path of ["/rt","/home","/root","/tmp","/lib/lean","/work","/bin"]) F.mkdirTree(path)
        F.writeFile("/bin/lean", "")
        F.mount(F.filesystems.NODEFS,{root: base + "/lib"},"/lib/lean")
        F.mount(F.filesystems.NODEFS,{root: base + "/work"},"/work")
        Module.ENV.LEAN_PATH = "/work:/lib/lean"
        Module.ENV.HOME = Module.ENV.TMPDIR = "/work"
        F.chdir("/work")
    }],
    onExit: status => {process.exitCode = status}
}
globalThis.require = require
globalThis.__filename = "/bin/lean.js"
globalThis.__dirname = "/bin"
vm.runInThisContext(fs.readFileSync(base + "/lean.js","utf8").replace("pthreadPoolSize=4","pthreadPoolSize=2"),{filename:"lean.js"})
