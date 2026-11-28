import { build } from 'esbuild';
const version = process.env.APP_VERSION || 'dev';
await build({
  entryPoints: ['src/main.js'], bundle: true, minify: true, format: 'iife', target: 'es2020',
  outfile: 'www/app.js', define: { __APP_VERSION__: JSON.stringify(version) },
});
console.log('built www/app.js version', version);
