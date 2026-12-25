'use strict';

const example = [
  '# Bellman–Ford 筆記',
  '',
  '每一輪依序掃描所有邊。若經由目前這條邊可以走得更短，就更新終點的距離。',
  '',
  '$$d[v] = \\min\\bigl(d[v],\\ d[u]+w(u,v)\\bigr)$$',
  '',
  '## 一輪怎麼做？',
  '',
  '| 目前掃到 | 檢查 | 更新 |',
  '| --- | --- | --- |',
  '| 邊 $u \\to v$ | $d[u] + w(u,v) < d[v]$ | 改寫 $d[v]$ |',
  '',
  '> 一整輪沒有更新時，就可以提前停止。',
].join('\n');

const get = (id) => document.getElementById(id);
const paper = get('paper');
const frame = get('paper-frame');
const tableControls = get('table-controls');
const viewport = get('viewport');
const sourceInput = get('source');
const clearMarkdown = get('clear-markdown');
const download = get('download');
const copy = get('copy');
const widthInput = get('width');
const heightInput = get('height');
const autoHeight = get('auto-height');
const transparentInput = get('transparent-background');
const transparentTableInput = get('transparent-table');
const fontInput = get('font-size');
const lineInput = get('line-height');
const blockSpacingInput = get('block-spacing');
const paddingInput = get('padding');
const diagramSizeInput = get('diagram-size');
const weightInput = get('font-weight');
const typefaceInput = get('typeface');
const themeInput = get('theme');
const clipboardAvailable = Boolean(navigator.clipboard?.write && window.ClipboardItem);
const defaults = { width: 1200, height: 600, font: 24, weight: '550', line: 1.4, blockSpacing: 2, padding: 4, diagramSize: 100, scale: 2 };
let renderedSource;
let diagramsReady = Promise.resolve();
let mermaidLoader;
let svgSanitizerLoader;
let diagramId = 0;
let showExample = true;
let renderTimer;
let scale = defaults.scale;
let lastWidth = defaults.width;
let lastHeight = defaults.height;
let dimensions = { width: defaults.width, height: defaults.height };
let exporting = false;
let tableEditors = [];

function report(message, isError = false) {
  const feedback = get('feedback');
  feedback.textContent = message;
  feedback.dataset.error = String(isError);
  if (message) get('resolution').title = message;
  else get('resolution').removeAttribute('title');
}

function addMath(markdown) {
  const delimiters = [
    { open: '$$', close: '$$', display: true },
    { open: '\\\\[', close: '\\\\]', display: true, escaped: true },
    { open: '\\\\(', close: '\\\\)', display: false, escaped: true },
    { open: '\\[', close: '\\]', display: true },
    { open: '\\(', close: '\\)', display: false },
    { open: '$', close: '$', display: false },
  ];
  markdown.inline.ruler.before('escape', 'math', (state, silent) => {
    const delimiter = delimiters.find(({ open }) => state.src.startsWith(open, state.pos));
    if (!delimiter) return false;
    const start = state.pos + delimiter.open.length;
    if (delimiter.open === '$' && /\s/.test(state.src[start] ?? ' ')) return false;
    let end = state.src.indexOf(delimiter.close, start);
    while (end !== -1 && delimiter.close.startsWith('$') && state.src[end - 1] === '\\') {
      end = state.src.indexOf(delimiter.close, end + delimiter.close.length);
    }
    if (end <= start) return false;
    const content = state.src.slice(start, end);
    if (delimiter.open === '$' && (/\n|\s$/.test(content) || /\d/.test(state.src[end + 1] ?? ''))) return false;
    if (!silent) {
      const token = state.push('math', '', 0);
      token.meta = delimiter;
      token.content = content;
    }
    state.pos = end + delimiter.close.length;
    return true;
  });
  markdown.block.ruler.before('fence', 'math_block', (state, startLine, endLine, silent) => {
    if (state.sCount[startLine] - state.blkIndent >= 4) return false;
    const firstLine = state.src.slice(state.bMarks[startLine] + state.tShift[startLine], state.eMarks[startLine]);
    const delimiter = delimiters.find(({ open, display }) => display && firstLine.startsWith(open));
    if (!delimiter) return false;
    let line = startLine;
    let content = firstLine.slice(delimiter.open.length);
    while (!content.trimEnd().endsWith(delimiter.close)) {
      line += 1;
      if (line >= endLine) return false;
      content += '\n' + state.src.slice(state.bMarks[line] + state.tShift[line], state.eMarks[line]);
    }
    if (silent) return true;
    const token = state.push('math', '', 0);
    token.block = true;
    token.meta = delimiter;
    token.content = content.trimEnd().slice(0, -delimiter.close.length).trim();
    state.line = line + 1;
    return true;
  }, { alt: ['paragraph', 'blockquote', 'list'] });
  markdown.renderer.rules.math = (tokens, index) => {
    const { content, meta } = tokens[index];
    if (!window.katex) return markdown.utils.escapeHtml(meta.open + content + meta.close);
    // Some Markdown sources add escapes inside math as well as to its delimiters.
    const tex = meta.escaped
      ? content.replace(/\\_(?=\{)/g, '_').replace(/(?<!\\)\\\\#/g, '\\#')
      : content;
    return window.katex.renderToString(tex, {
      displayMode: meta.display,
      throwOnError: false,
      output: 'html',
      maxExpand: 500,
    });
  };
}

function addDiagrams(markdown) {
  function diagramMarkup(kind, source) {
    return '<figure class="diagram" data-diagram="' + kind + '">' +
      markdown.utils.escapeHtml(source) + '</figure>\n';
  }

  const renderFence = markdown.renderer.rules.fence;
  markdown.renderer.rules.fence = (tokens, index, ...args) => {
    const token = tokens[index];
    const kind = token.info.trim().split(/\s+/, 1)[0].toLowerCase();
    return kind === 'mermaid' || kind === 'svg'
      ? diagramMarkup(kind, token.content)
      : renderFence(tokens, index, ...args);
  };
  markdown.block.ruler.before('html_block', 'svg_diagram', (state, startLine, endLine, silent) => {
    if (state.sCount[startLine] - state.blkIndent >= 4) return false;
    const firstLine = state.bMarks[startLine] + state.tShift[startLine];
    if (!/^<svg(?:\s|>)/i.test(state.src.slice(firstLine, state.eMarks[startLine]))) return false;
    const closing = /<\/svg\s*>/gi;
    closing.lastIndex = firstLine;
    const end = closing.exec(state.src);
    if (!end || end.index >= state.eMarks[endLine - 1]) return false;
    let line = startLine;
    while (end.index > state.eMarks[line]) line += 1;
    if (state.src.slice(closing.lastIndex, state.eMarks[line]).trim()) return false;
    if (silent) return true;
    const token = state.push('svg_diagram', '', 0);
    token.content = state.src.slice(firstLine, closing.lastIndex);
    state.line = line + 1;
    return true;
  }, { alt: ['paragraph', 'blockquote', 'list'] });
  markdown.renderer.rules.svg_diagram = (tokens, index) => diagramMarkup('svg', tokens[index].content);
}

function loadMermaid() {
  mermaidLoader ??= import('https://cdn.jsdelivr.net/npm/mermaid@12.4.1/dist/mermaid.esm.min.mjs')
    .then(({ default: mermaid }) => {
      mermaid.initialize({
        startOnLoad: false,
        securityLevel: 'strict',
        htmlLabels: false,
        maxTextSize: 50000,
        maxEdges: 500,
        suppressErrorRendering: true,
        secure: ['secure', 'securityLevel', 'startOnLoad', 'maxTextSize', 'maxEdges', 'suppressErrorRendering', 'htmlLabels', 'flowchart'],
      });
      return mermaid;
    }).catch((error) => {
      mermaidLoader = undefined;
      throw error;
    });
  return mermaidLoader;
}

function loadSvgSanitizer() {
  svgSanitizerLoader ??= import('https://cdn.jsdelivr.net/npm/dompurify@3.5.1/dist/purify.es.mjs')
    .then(({ default: purifier }) => purifier)
    .catch((error) => {
      svgSanitizerLoader = undefined;
      throw error;
    });
  return svgSanitizerLoader;
}

async function renderDiagrams(figures) {
  for (const figure of figures) {
    if (!paper.contains(figure)) return;
    const kind = figure.dataset.diagram;
    const label = kind === 'mermaid' ? 'Mermaid 圖表' : 'SVG 圖片';
    const source = figure.textContent.trim();
    figure.textContent = '正在載入' + label + '…';
    try {
      const purifier = await loadSvgSanitizer();
      if (!paper.contains(figure)) return;
      const mermaid = kind === 'mermaid' ? await loadMermaid() : null;
      if (!paper.contains(figure)) return;
      const markup = mermaid ? (await mermaid.render('markdown-diagram-' + ++diagramId, source)).svg : source;
      if (!paper.contains(figure)) return;
      if (!purifier.isSupported) throw new Error('SVG sanitization unavailable');
      const fragment = purifier.sanitize(markup, {
        USE_PROFILES: { svg: true, svgFilters: true },
        FORBID_TAGS: ['foreignObject'],
        RETURN_DOM_FRAGMENT: true,
      });
      const svg = fragment.firstElementChild;
      if (!svg || svg.localName !== 'svg' || svg.nextElementSibling) throw new Error('Invalid SVG');
      const viewBox = svg.getAttribute('viewBox')?.trim().split(/[\s,]+/).map(Number);
      if (viewBox?.length === 4 && viewBox.every(Number.isFinite) && viewBox[2] > 0 && viewBox[3] > 0) {
        for (const [attribute, size] of [['width', viewBox[2]], ['height', viewBox[3]]]) {
          if (!svg.hasAttribute(attribute) || svg.getAttribute(attribute).endsWith('%')) svg.setAttribute(attribute, size);
        }
      }
      // SVG stays in image mode so embedded code and links are inert.
      const image = new Image();
      image.alt = label;
      image.src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(new XMLSerializer().serializeToString(svg));
      await image.decode();
      if (paper.contains(figure)) figure.replaceChildren(image);
    } catch {
      figure.classList.add('diagram-error');
      figure.textContent = label + '無法顯示，請確認圖表語法。';
    }
    if (paper.contains(figure)) updateLayout();
  }
}

function parseNumber(input, fallback) {
  const value = input.valueAsNumber;
  return Number.isFinite(value) ? Math.min(Number(input.max), Math.max(Number(input.min), Math.round(value))) : fallback;
}

function applyTableSizing({ table, columns, sizing }) {
  table.style.width = sizing.width ?? '';
  columns.forEach((column, index) => {
    column.style.width = sizing.columns?.[index] ?? '';
  });
}

function startTableResize(editor, boundary) {
  const { table, sizing } = editor;
  if (boundary === -1) {
    const container = table.parentElement;
    const styles = getComputedStyle(container);
    const available = container.clientWidth - parseFloat(styles.paddingLeft) - parseFloat(styles.paddingRight);
    const width = table.offsetWidth;
    const minimum = Math.min(width, available, Math.max(96, editor.columns.length * 48));
    return (delta) => {
      const next = Math.max(minimum, Math.min(available, width + delta));
      sizing.width = (next / available * 100) + '%';
    };
  }

  const widths = Array.from(table.rows[0].cells, (cell) => cell.getBoundingClientRect().width);
  const total = widths.reduce((sum, width) => sum + width, 0);
  const previewScale = paper.getBoundingClientRect().width / dimensions.width;
  const left = widths[boundary];
  const right = widths[boundary + 1];
  const minimumLeft = Math.min(left, 48 * previewScale);
  const minimumRight = Math.min(right, 48 * previewScale);
  return (delta) => {
    const change = Math.max(minimumLeft - left, Math.min(right - minimumRight, delta * previewScale));
    widths[boundary] = left + change;
    widths[boundary + 1] = right - change;
    sizing.columns = widths.map((width) => (width / total * 100) + '%');
  };
}

function makeTableGrip(editor, boundary, label) {
  const grip = document.createElement('button');
  grip.type = 'button';
  grip.className = 'table-grip';
  grip.setAttribute('aria-label', label);
  grip.title = label;
  if (boundary === -1) grip.dataset.edge = '';
  let drag;
  let pendingFrame = 0;
  const apply = (resize, delta) => {
    resize(delta);
    applyTableSizing(editor);
    updateLayout();
  };

  grip.addEventListener('pointerdown', (event) => {
    if (exporting || drag || !event.isPrimary || event.button !== 0) return;
    const previewScale = paper.getBoundingClientRect().width / dimensions.width;
    drag = { id: event.pointerId, start: event.clientX, previewScale, resize: startTableResize(editor, boundary) };
    grip.setPointerCapture(event.pointerId);
    event.preventDefault();
  });
  grip.addEventListener('pointermove', (event) => {
    if (drag?.id !== event.pointerId || exporting) return;
    const delta = (event.clientX - drag.start) / drag.previewScale;
    cancelAnimationFrame(pendingFrame);
    pendingFrame = requestAnimationFrame(() => {
      if (drag && !exporting && grip.isConnected) apply(drag.resize, delta);
    });
  });
  grip.addEventListener('pointerup', (event) => {
    if (drag?.id !== event.pointerId) return;
    cancelAnimationFrame(pendingFrame);
    const delta = (event.clientX - drag.start) / drag.previewScale;
    if (!exporting && (delta !== 0 || pendingFrame)) apply(drag.resize, delta);
    pendingFrame = 0;
    drag = undefined;
  });
  grip.addEventListener('lostpointercapture', () => {
    cancelAnimationFrame(pendingFrame);
    pendingFrame = 0;
    drag = undefined;
  });
  grip.addEventListener('keydown', (event) => {
    if (exporting || drag || !['ArrowLeft', 'ArrowRight'].includes(event.key)) return;
    event.preventDefault();
    const delta = (event.key === 'ArrowLeft' ? -1 : 1) * (event.shiftKey ? 36 : 12);
    apply(startTableResize(editor, boundary), delta);
  });
  tableControls.append(grip);
  return grip;
}

function setupTableEditors() {
  const previous = new Map();
  for (const { signature, sizing } of tableEditors) {
    if (!previous.has(signature)) previous.set(signature, []);
    previous.get(signature).push(sizing);
  }
  tableControls.replaceChildren();
  tableEditors = Array.from(paper.querySelectorAll('table'), (table, index) => {
    const signature = table.outerHTML;
    const group = document.createElement('colgroup');
    const columns = Array.from(table.rows[0].cells, () => document.createElement('col'));
    group.append(...columns);
    table.prepend(group);
    const sizing = previous.get(signature)?.shift() ?? {};
    const editor = { table, columns, signature, sizing };
    const label = '表格 ' + (index + 1);
    editor.grips = columns.slice(1).map((_, boundary) => makeTableGrip(editor, boundary, label + '：調整第 ' + (boundary + 1) + '、' + (boundary + 2) + ' 欄'));
    editor.grips.push(makeTableGrip(editor, -1, label + '：調整整張表格寬度'));
    applyTableSizing(editor);
    return editor;
  });
  get('table-hint').hidden = tableEditors.length === 0;
}

function positionTableGrips() {
  if (!tableEditors.length) return;
  const frameBounds = frame.getBoundingClientRect();
  const positions = tableEditors.map(({ table, grips }) => {
    const bounds = table.getBoundingClientRect();
    const cells = Array.from(table.rows[0].cells, (cell) => cell.getBoundingClientRect());
    const headerY = Math.min(bounds.top + 22, (cells[0].top + cells[0].bottom) / 2);
    return grips.map((grip, index) => {
      const isEdge = index === grips.length - 1;
      return {
        grip,
        x: (isEdge ? bounds.right - 17 : cells[index].right) - frameBounds.left,
        y: (isEdge ? bounds.bottom - 7 : headerY) - frameBounds.top,
      };
    });
  });
  for (const { grip, x, y } of positions.flat()) {
    grip.hidden = y < 0 || y >= frameBounds.height || x < 0 || x >= frameBounds.width;
    grip.style.left = x + 'px';
    grip.style.top = y + 'px';
  }
}

function updateLayout() {
  lastWidth = parseNumber(widthInput, lastWidth);
  if (!autoHeight.checked) lastHeight = parseNumber(heightInput, lastHeight);
  const width = lastWidth;
  const padding = Number(paddingInput.value);
  const blockSpacing = blockSpacingInput.value;
  paper.style.width = width + 'px';
  paper.style.height = 'auto';
  paper.style.fontSize = fontInput.value + 'px';
  paper.style.lineHeight = lineInput.value;
  paper.style.setProperty('--block-spacing', blockSpacing + 'px');
  paper.style.padding = padding + 'px';
  paper.style.fontWeight = weightInput.value;
  paper.dataset.typeface = typefaceInput.value;
  paper.dataset.transparent = String(transparentInput.checked);
  frame.dataset.transparent = paper.dataset.transparent;
  paper.dataset.transparentTable = String(transparentTableInput.checked);
  document.documentElement.dataset.theme = themeInput.value;
  const diagramSize = Number(diagramSizeInput.value);
  get('diagram-size-setting').hidden = !paper.querySelector('[data-diagram]');
  get('diagram-size-value').value = diagramSize + '%';
  for (const image of paper.querySelectorAll('[data-diagram] img')) {
    image.style.width = `min(${image.naturalWidth * diagramSize / 100}px, ${diagramSize}%)`;
  }
  const contentHeight = renderedSource ? Math.ceil(paper.offsetHeight) : dimensions.height;
  const height = autoHeight.checked ? contentHeight : lastHeight;
  paper.style.height = height + 'px';
  heightInput.disabled = autoHeight.checked;
  if (autoHeight.checked) heightInput.value = contentHeight;
  dimensions = { width, height };

  const styles = getComputedStyle(viewport);
  const available = viewport.clientWidth - parseFloat(styles.paddingLeft) - parseFloat(styles.paddingRight);
  const previewScale = Math.min(1, Math.max(1, available) / width);
  paper.style.transform = 'scale(' + previewScale + ')';
  frame.style.width = width * previewScale + 'px';
  frame.style.height = height * previewScale + 'px';
  positionTableGrips();

  get('resolution').textContent = renderedSource ? (width * scale) + ' × ' + (height * scale) + ' px' : '—';
  get('font-value').value = fontInput.value + ' px';
  get('line-value').value = Number(lineInput.value).toFixed(2);
  get('block-spacing-value').value = blockSpacing + ' px';
  get('padding-value').value = padding + ' px';
  document.querySelectorAll('[data-width]').forEach((button) => {
    button.setAttribute('aria-pressed', String(Number(button.dataset.width) === width));
  });
  document.querySelectorAll('[data-scale]').forEach((button) => {
    button.setAttribute('aria-pressed', String(Number(button.dataset.scale) === scale));
  });
  const notes = [];
  if (renderedSource && height < contentHeight) notes.push('部分內容超出高度，輸出時會裁切。');
  if (renderedSource && paper.scrollWidth > width + 1) notes.push('部分內容超出寬度，可加寬或縮小字級。');
  const notice = get('notice');
  notice.textContent = notes.join(' ');
  notice.hidden = notes.length === 0;
}

function replaceFailedImage(image) {
  const label = document.createElement('span');
  label.textContent = '［圖片無法讀取' + (image.alt ? '｜' + image.alt : '') + '］';
  image.replaceWith(label);
  updateLayout();
}

function syncEditorButtons() {
  download.disabled = exporting || !renderedSource;
  copy.disabled = download.disabled;
  clearMarkdown.disabled = exporting || (!renderedSource && !sourceInput.value);
}

function render() {
  const source = sourceInput.value.trim() ? sourceInput.value : (showExample ? example : '');
  if (source === renderedSource) {
    syncEditorButtons();
    return;
  }
  renderedSource = source;
  frame.hidden = !source;
  syncEditorButtons();
  const template = document.createElement('template');
  template.innerHTML = markdown.render(source);
  for (const image of template.content.querySelectorAll('img')) {
    image.crossOrigin = 'anonymous';
    image.referrerPolicy = 'no-referrer';
    image.addEventListener('load', updateLayout);
    image.addEventListener('error', () => replaceFailedImage(image));
  }
  paper.replaceChildren(template.content);
  setupTableEditors();
  diagramsReady = renderDiagrams(paper.querySelectorAll('[data-diagram]'));
  updateLayout();
  document.fonts?.ready.then(updateLayout);
}

const mathDelimiterSelector = '.katex .delimsizing';

function getTallBraceSide(delimiter) {
  if (delimiter.textContent.includes('⎨')) return 'left';
  if (delimiter.textContent.includes('⎬')) return 'right';
  return null;
}

function makeTallBraceSvg(width, height, color, side) {
  const tip = width * .77;
  const shoulder = width * .47;
  const cusp = width * .19;
  const stroke = width * .11;
  const curve = Math.min(width * .77, height / 7);
  const middle = height / 2;
  const top = stroke / 2;
  const bottom = height - top;
  const mirror = side === 'right' ? 'transform="translate(' + width + ' 0) scale(-1 1)"' : '';
  const path = [
    'M ' + tip + ' ' + top,
    'Q ' + shoulder + ' ' + (top + curve * .35) + ' ' + shoulder + ' ' + (top + curve),
    'V ' + (middle - curve),
    'Q ' + shoulder + ' ' + (middle - curve * .28) + ' ' + cusp + ' ' + middle,
    'Q ' + shoulder + ' ' + (middle + curve * .28) + ' ' + shoulder + ' ' + (middle + curve),
    'V ' + (bottom - curve),
    'Q ' + shoulder + ' ' + (bottom - curve * .35) + ' ' + tip + ' ' + bottom,
  ].join(' ');
  return '<svg xmlns="http://www.w3.org/2000/svg" width="' + width + '" height="' + height +
    '" viewBox="0 0 ' + width + ' ' + height + '"><path ' + mirror + ' d="' + path +
    '" fill="none" stroke="' + color + '" stroke-width="' + stroke +
    '" stroke-linecap="round" stroke-linejoin="round"/></svg>';
}

function collectMathDelimiters(element, previewScale) {
  const paperBounds = element.getBoundingClientRect();
  const serialize = new XMLSerializer();
  function position(bounds) {
    return {
      x: (bounds.left - paperBounds.left) / previewScale,
      y: (bounds.top - paperBounds.top) / previewScale,
      width: bounds.width / previewScale,
      height: bounds.height / previewScale,
    };
  }
  return Array.from(element.querySelectorAll(mathDelimiterSelector)).flatMap((delimiter) => {
    const side = getTallBraceSide(delimiter);
    const stack = side && delimiter.querySelector('.vlist-t');
    if (stack) {
      const bounds = position(stack.getBoundingClientRect());
      // The inline table includes a baseline spacer outside the delimiter's ink width.
      bounds.width = delimiter.getBoundingClientRect().width / previewScale;
      const source = makeTallBraceSvg(bounds.width, bounds.height, getComputedStyle(delimiter).color, side);
      return [{ ...bounds, source }];
    }
    return Array.from(delimiter.querySelectorAll('svg'), (svg) => {
      const bounds = position(svg.getBoundingClientRect());
      const imageSvg = svg.cloneNode(true);
      imageSvg.setAttribute('width', bounds.width);
      imageSvg.setAttribute('height', bounds.height);
      imageSvg.setAttribute('fill', getComputedStyle(svg).color);
      return { ...bounds, source: serialize.serializeToString(imageSvg) };
    });
  }).filter(({ width, height }) => width > 0 && height > 0);
}

async function drawVectorDetails(canvas, delimiters, diagrams, scale) {
  if (!delimiters.length && !diagrams.length) return;
  const images = await Promise.all(delimiters.map(async ({ source }) => {
    const image = new Image();
    image.src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(source);
    await image.decode();
    return image;
  }));

  const context = canvas.getContext('2d');
  context.save();
  context.setTransform(scale, 0, 0, scale, 0, 0);
  for (const [index, { x, y, width, height }] of delimiters.entries()) {
    context.drawImage(images[index], x, y, width, height);
  }
  for (const { image, x, y, width, height } of diagrams) {
    // Rasterize at the browser's diagram size first so SVG text survives canvas scaling.
    const layer = document.createElement('canvas');
    layer.width = Math.ceil(width);
    layer.height = Math.ceil(height);
    layer.getContext('2d').drawImage(image, 0, 0, layer.width, layer.height);
    context.drawImage(layer, x, y, width, height);
  }
  context.restore();
}

async function createPng() {
  clearTimeout(renderTimer);
  render();
  await diagramsReady;
  await document.fonts?.ready;
  await Promise.all(Array.from(paper.querySelectorAll('img'), (image) => image.decode().catch(() => {})));
  updateLayout();
  const { width, height } = dimensions;
  const exportScale = scale;
  if (width * height * exportScale ** 2 > 16_000_000 || Math.max(width, height) * exportScale > 16384) {
    throw new Error('圖片尺寸超出瀏覽器限制，請降低倍率或縮小尺寸。');
  }
  const name = (paper.querySelector('h1, h2, h3')?.textContent || 'markdown')
    .trim().replace(/[<>:"/\\|?*\x00-\x1f]/g, '-').slice(0, 65) || 'markdown';
  const paperBounds = paper.getBoundingClientRect();
  const previewScale = paperBounds.width / width;
  const mathDelimiters = collectMathDelimiters(paper, previewScale);
  const diagramImages = Array.from(paper.querySelectorAll('[data-diagram] img'), (image) => {
    const bounds = image.getBoundingClientRect();
    return {
      image,
      x: (bounds.left - paperBounds.left) / previewScale,
      y: (bounds.top - paperBounds.top) / previewScale,
      width: bounds.width / previewScale,
      height: bounds.height / previewScale,
    };
  }).filter(({ width, height }) => width > 0 && height > 0);
  const canvas = await window.html2canvas(paper, {
    width, height, scale: exportScale, backgroundColor: null, useCORS: true, logging: false,
    scrollX: 0, scrollY: 0,
    onclone: (clonedDocument, clonedPaper) => {
      clonedDocument.body.append(clonedPaper);
      clonedPaper.style.transform = 'none';
      clonedPaper.style.position = 'absolute';
      clonedPaper.style.top = '0';
      clonedPaper.style.left = '0';
      for (const image of clonedPaper.querySelectorAll('[data-diagram] img')) {
        image.style.visibility = 'hidden';
      }
      // Canvas receives the delimiter SVGs separately, at the positions measured in the preview.
      for (const delimiter of clonedPaper.querySelectorAll(mathDelimiterSelector)) {
        if (getTallBraceSide(delimiter) && delimiter.querySelector('.vlist-t')) {
          delimiter.style.visibility = 'hidden';
        } else {
          for (const svg of delimiter.querySelectorAll('svg')) svg.style.visibility = 'hidden';
        }
      }
    },
  });
  await drawVectorDetails(canvas, mathDelimiters, diagramImages, exportScale);
  const blob = await new Promise((resolve) => canvas.toBlob(resolve, 'image/png'));
  if (!blob) throw new Error('瀏覽器無法產生圖片，請降低倍率後再試。');
  return { blob, name, width: canvas.width, height: canvas.height };
}

function downloadPng({ blob, name }) {
  const url = URL.createObjectURL(blob);
  const link = document.createElement('a');
  link.href = url;
  link.download = name + '.png';
  document.body.append(link);
  link.click();
  link.remove();
  setTimeout(() => URL.revokeObjectURL(url), 60000);
}

async function exportImage(shouldCopy) {
  if (exporting || !renderedSource) return;
  if (shouldCopy && !clipboardAvailable) {
    report('此瀏覽器無法複製圖片，請使用「下載 PNG」。', true);
    return;
  }
  exporting = true;
  sourceInput.readOnly = true;
  syncEditorButtons();
  const action = shouldCopy ? copy : download;
  const label = action.textContent;
  action.textContent = '產生中…';
  report('');
  try {
    const png = createPng();
    let clipboardError;
    if (shouldCopy) {
      // Safari requires the write call within the click, before rendering awaits.
      const clipboardData = png.then(({ blob }) => blob);
      clipboardData.catch(() => {});
      try {
        await navigator.clipboard.write([new ClipboardItem({ 'image/png': clipboardData })]);
      } catch (error) {
        clipboardError = error;
      }
    }
    const result = await png;
    if (clipboardError) throw new Error('瀏覽器未允許複製圖片，請使用「下載 PNG」。');
    if (!shouldCopy) downloadPng(result);
    const verb = shouldCopy ? '已複製' : '已產生';
    report(verb + ' ' + result.width + ' × ' + result.height + ' px 的 PNG。');
  } catch (error) {
    report(error.message || '圖片產生失敗，請再試一次。', true);
  } finally {
    exporting = false;
    sourceInput.readOnly = false;
    syncEditorButtons();
    action.textContent = label;
  }
}

const markdown = window.markdownit?.({ html: false });
if (markdown && window.html2canvas) {
  addMath(markdown);
  addDiagrams(markdown);
  render();
  download.addEventListener('click', () => exportImage(false));
  copy.addEventListener('click', () => exportImage(true));
  sourceInput.addEventListener('input', () => {
    showExample = false;
    report('');
    clearTimeout(renderTimer);
    renderTimer = setTimeout(render, 100);
  });
  clearMarkdown.addEventListener('click', () => {
    clearTimeout(renderTimer);
    sourceInput.value = '';
    showExample = false;
    report('');
    render();
    sourceInput.focus();
  });
  for (const input of [widthInput, heightInput, fontInput, lineInput, blockSpacingInput, paddingInput, diagramSizeInput]) {
    input.addEventListener('input', () => { report(''); updateLayout(); });
  }
  transparentInput.addEventListener('change', () => { report(''); updateLayout(); });
  for (const input of [weightInput, typefaceInput, themeInput, transparentTableInput]) {
    input.addEventListener('change', () => {
      report('');
      updateLayout();
      document.fonts?.ready.then(updateLayout);
    });
  }
  widthInput.addEventListener('change', () => { widthInput.value = lastWidth; });
  heightInput.addEventListener('change', () => { heightInput.value = lastHeight; });
  autoHeight.addEventListener('change', () => {
    if (!autoHeight.checked) heightInput.value = dimensions.height;
    report('');
    updateLayout();
  });
  document.querySelectorAll('[data-width]').forEach((button) => button.addEventListener('click', () => {
    widthInput.value = button.dataset.width;
    report('');
    updateLayout();
  }));
  document.querySelectorAll('[data-scale]').forEach((button) => button.addEventListener('click', () => {
    scale = Number(button.dataset.scale);
    report('');
    updateLayout();
  }));
  get('reset').addEventListener('click', () => {
    widthInput.value = defaults.width;
    lastHeight = defaults.height;
    autoHeight.checked = true;
    transparentInput.checked = false;
    transparentTableInput.checked = false;
    fontInput.value = defaults.font;
    lineInput.value = defaults.line;
    blockSpacingInput.value = defaults.blockSpacing;
    paddingInput.value = defaults.padding;
    diagramSizeInput.value = defaults.diagramSize;
    weightInput.value = defaults.weight;
    typefaceInput.value = 'sans';
    themeInput.value = 'green';
    scale = defaults.scale;
    for (const editor of tableEditors) {
      editor.sizing = {};
      applyTableSizing(editor);
    }
    report('');
    updateLayout();
    document.fonts?.ready.then(updateLayout);
  });
  window.addEventListener('resize', updateLayout);
} else {
  report('元件載入失敗，請重新整理頁面。', true);
}
